import FixedCoupling.RgNw2
import FixedCoupling.RgNw5
/-!
# Moments of different smeared fields are bounded by sums over pairings

This is (N) of `annulus.md`, section 2, for fields of the form `χ_i = ∑_x a_i(x) φ_x + ξ_i`: `φ` satisfies Newman's inequality (`nw_New`), `ξ` is independent of `φ`,
centred and Gaussian (`nw_Wick`), and the weights `a_i` have any sign (kernels, derivatives).
* `nw_New.pairs`, `nw_Wick.pairs`: the case without noise, and Wick's rule as a sum over pairings.
* `nw_abs`: signed weights are estimated by their absolute values.
* `nw_local`: `|E ∏ χ_i| ≤ ∑_{pairings} ∏ Ḡ(i,j)`, `Ḡ(i,j) = ∑ |a_i(x)| ⟨φ_x φ_y⟩ |a_j(y)| + |E ξ_i ξ_j|`.
* `nw_local_smear`: the same for `χ(f_i) = ∑_y f_i(y) χ_y`, `χ_y = ∑_x k(y,x) φ_x + ξ_y`, `Ḡ = |k| G |k|ᵀ + |D|`.
* `nw_local_mom`: `|E ∏_{i ∈ I} χ_i| ≤ (n-1)!! M^(n/2)` if all `Ḡ(i,j) ≤ M`, and for one field `E χ^(2m) ≤ (2m-1)!! Ḡ(χ,χ)^m`.
* `nw_W_cross`: an odd number of local fields and an odd number of others: at least one pair joins the two groups (use in (Q) of `annulus.md`, section 4).
-/
open Finset MeasureTheory
namespace Rg

variable {Ω Ω' S U ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [DecidableEq ι] {P : Measure Ω} {Q : Measure Ω'} {φ : S → Ω → ℝ} {ξ : ι → Ω' → ℝ}

/-- The two-point function as a function of pairs. -/
noncomputable def nw_K (P : Measure Ω) (Y : ι → Ω → ℝ) : Sym2 ι → ℝ := Sym2.lift ⟨fun i j => ∫ ω, Y i ω * Y j ω ∂P, fun i j => by simp only [mul_comm]⟩

omit [DecidableEq ι] in
lemma nw_K_mk (Y : ι → Ω → ℝ) (i j : ι) : nw_K P Y s(i, j) = ∫ ω, Y i ω * Y j ω ∂P := rfl

/-- A family with Newman's inequality satisfies the recursion of the pairings. -/
lemma nw_New.toSub {Y : ι → Ω → ℝ} (h : nw_New P Y) : nw_Sub (nw_K P Y) fun I => ∫ ω, ∏ i ∈ I, Y i ω ∂P where
  ker e := by induction e using Sym2.ind with | _ i j => exact h.two i j
  nonneg I := h.pos' I id
  empty := by have := h.prob; simp
  step x I hx := by simp only [prod_insert hx]; exact h.fin x I id

/-- **The n-point function is at most the sum over all pairings.** -/
theorem nw_New.pairs (h : nw_New P φ) (I : Finset ι) (p : ι → S) : ∫ ω, ∏ i ∈ I, φ (p i) ω ∂P ≤ nw_W (nw_K P fun i => φ (p i)) I :=
  (h.sub p).toSub.le_W I

/-- **Wick's rule.** -/
theorem nw_Wick.pairs (h : nw_Wick Q ξ) (I : Finset ι) : ∫ ω, ∏ i ∈ I, ξ i ω ∂Q = nw_W (nw_K Q ξ) I := by
  induction k : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have := h.prob
      rw [nw_W_empty]; simp
    · rw [← insert_erase hx, nw_W_insert _ (notMem_erase x I)]
      simp only [prod_insert (notMem_erase x I)]
      refine (h.fin x _ id).trans (sum_congr rfl fun i hi => ?_)
      have c1 := card_erase_of_mem hi
      have c2 := card_erase_of_mem hx
      have c3 := card_pos.2 ⟨x, hx⟩
      rw [← ih _ (by omega) _ rfl, nw_K_mk]; rfl

lemma nw_W_abs (G : Sym2 ι → ℝ) (I : Finset ι) : |nw_W G I| ≤ nw_W (fun e => |G e|) I := by
  unfold nw_W
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun P _ => ?_)
  exact abs_prod _ _

/-! ### Weights of any sign -/

omit [DecidableEq ι] in
/-- Signed weights are estimated by their absolute values. -/
theorem nw_abs (h : nw_New P φ) (s : ι → Finset S) (a : ι → S → ℝ) (I : Finset ι) :
    |∫ ω, ∏ i ∈ I, nw_Y φ s a i ω ∂P| ≤ ∫ ω, ∏ i ∈ I, nw_Y φ s (fun i x => |a i x|) i ω ∂P := by
  simp only [nw_re I]
  rw [nw_lin0 s a h.int, nw_lin0 s (fun i x => |a i x|) h.int]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [abs_mul, abs_prod, abs_of_nonneg (h.pos _ _)]

omit [DecidableEq ι] in
/-- The two-point function of linear combinations. -/
lemma nw_two_lin (h : nw_Int P φ) (s : ι → Finset S) (a : ι → S → ℝ) (i j : ι) :
    ∫ ω, nw_Y φ s a i ω * nw_Y φ s a j ω ∂P = ∑ x ∈ s i, ∑ y ∈ s j, a i x * a j y * ∫ ω, φ x ω * φ y ω ∂P := by
  unfold nw_Y
  simp only [sum_mul_sum]
  have e : ∀ x y ω, a i x * φ x ω * (a j y * φ y ω) = a i x * a j y * (φ x ω * φ y ω) := fun x y ω => by ring
  simp only [e]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (h.two x y).const_mul _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (h.two x y).const_mul _]
  exact sum_congr rfl fun y _ => integral_const_mul _ _

/-! ### Independent Gaussian noise -/

/-- The expansion for two independent families. -/
lemma nw_split {Y : ι → Ω → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hY : nw_Int P Y) (hξ : nw_Int Q ξ) (I : Finset ι) :
    ∫ ω, ∏ i ∈ I, (Y i ω.1 + ξ i ω.2) ∂P.prod Q = ∑ J ∈ I.powerset, (∫ ω, ∏ i ∈ J, Y i ω ∂P) * ∫ ω, ∏ i ∈ I \ J, ξ i ω ∂Q := by
  simp only [prod_add]
  rw [integral_finsetSum _ fun J _ => Integrable.mul_prod (f := fun ω => ∏ i ∈ J, Y i ω) (g := fun ω => ∏ i ∈ I \ J, ξ i ω) (hY.fin J id) (hξ.fin (I \ J) id)]
  exact sum_congr rfl fun J _ => integral_prod_mul (fun ω => ∏ i ∈ J, Y i ω) fun ω => ∏ i ∈ I \ J, ξ i ω

/-- **(N) of `annulus.md`**: products of different fields `∑_x a_i(x) φ_x + ξ_i`. -/
theorem nw_local (hφ : nw_New P φ) (hξ : nw_Wick Q ξ) (s : ι → Finset S) (a : ι → S → ℝ) {G : Sym2 ι → ℝ}
    (hG : ∀ i j, ∑ x ∈ s i, ∑ y ∈ s j, |a i x| * |a j y| * ∫ ω, φ x ω * φ y ω ∂P + |∫ ω, ξ i ω * ξ j ω ∂Q| ≤ G s(i, j)) (I : Finset ι) :
    |∫ ω, ∏ i ∈ I, (∑ x ∈ s i, a i x * φ x ω.1 + ξ i ω.2) ∂P.prod Q| ≤ nw_W G I := by
  have := hφ.prob
  have := hξ.prob
  have hA := hφ.lin (s := s) (w := fun i x => |a i x|) fun _ _ _ => abs_nonneg _
  have c := hA.toSub.conv (nw_Sub.of_W (G := fun e => |nw_K Q ξ e|) fun _ => abs_nonneg _)
  refine (?_ : _ ≤ _).trans ((c.le_W I).trans (nw_W_mono c.ker (fun e => ?_) I))
  · have e := nw_split (Y := nw_Y φ s a) (hφ.int.lin s a) hξ.int I
    unfold nw_Y at e
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (nw_abs hφ s a J) ?_ (abs_nonneg _) (hA.pos' J id)
    rw [hξ.pairs]; exact nw_W_abs _ _
  · induction e using Sym2.ind with
    | _ i j => rw [nw_K_mk, nw_K_mk, nw_two_lin hφ.int]; exact hG i j

/-- **The form with kernels.** `χ_y = ∑_x k(y,x) φ_x + ξ_y`, `Ḡ = |k| G |k|ᵀ + |D|`, `χ(f_i) = ∑_y f_i(y) χ_y`. -/
theorem nw_local_smear {ξ : U → Ω' → ℝ} (hφ : nw_New P φ) (hξ : nw_Wick Q ξ) (s : Finset S) (u : Finset U) (k : U → S → ℝ) (f : ι → U → ℝ) {Gb : U → U → ℝ}
    (hG : ∀ y z, ∑ x ∈ s, ∑ x' ∈ s, |k y x| * |k z x'| * ∫ ω, φ x ω * φ x' ω ∂P + |∫ ω, ξ y ω * ξ z ω ∂Q| ≤ Gb y z) {G : Sym2 ι → ℝ}
    (hf : ∀ i j, ∑ y ∈ u, ∑ z ∈ u, |f i y| * |f j z| * Gb y z ≤ G s(i, j)) (I : Finset ι) :
    |∫ ω, ∏ i ∈ I, ∑ y ∈ u, f i y * (∑ x ∈ s, k y x * φ x ω.1 + ξ y ω.2) ∂P.prod Q| ≤ nw_W G I := by
  have hZ := hξ.lin (s := fun _ : ι => u) (w := f)
  have h := nw_local hφ hZ (fun _ => s) (fun i x => ∑ y ∈ u, f i y * k y x) (G := G) (fun i j => ?_) I
  · refine le_of_eq_of_le ?_ h
    congr 2; ext ω
    refine prod_congr rfl fun i _ => ?_
    unfold nw_Y
    simp only [mul_add, sum_add_distrib, sum_mul, mul_sum]
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  · refine le_trans ?_ (hf i j)
    rw [nw_two_lin hξ.int]
    have b1 : ∑ x ∈ s, ∑ x' ∈ s, |∑ y ∈ u, f i y * k y x| * |∑ y ∈ u, f j y * k y x'| * ∫ ω, φ x ω * φ x' ω ∂P ≤
        ∑ y ∈ u, ∑ z ∈ u, |f i y| * |f j z| * ∑ x ∈ s, ∑ x' ∈ s, |k y x| * |k z x'| * ∫ ω, φ x ω * φ x' ω ∂P := by
      have t : ∀ (g : U → ℝ) x, |∑ y ∈ u, g y * k y x| ≤ ∑ y ∈ u, |g y| * |k y x| := fun g x =>
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => abs_mul _ _)
      calc _ ≤ ∑ x ∈ s, ∑ x' ∈ s, (∑ y ∈ u, |f i y| * |k y x|) * (∑ y ∈ u, |f j y| * |k y x'|) * ∫ ω, φ x ω * φ x' ω ∂P :=
            sum_le_sum fun x _ => sum_le_sum fun x' _ => mul_le_mul_of_nonneg_right (mul_le_mul (t _ x) (t _ x') (abs_nonneg _) (sum_nonneg fun _ _ => by positivity)) (hφ.two x x')
        _ = ∑ x ∈ s, ∑ x' ∈ s, ∑ y ∈ u, ∑ z ∈ u, |f i y| * |f j z| * (|k y x| * |k z x'| * ∫ ω, φ x ω * φ x' ω ∂P) :=
            sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by
              rw [sum_mul_sum, sum_mul]
              refine sum_congr rfl fun y _ => ?_
              rw [sum_mul]
              exact sum_congr rfl fun z _ => by ring
        _ = _ := by
            simp only [mul_sum]
            rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
            refine sum_congr rfl fun y _ => ?_
            rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    have b2 : |∑ y ∈ u, ∑ z ∈ u, f i y * f j z * ∫ ω, ξ y ω * ξ z ω ∂Q| ≤ ∑ y ∈ u, ∑ z ∈ u, |f i y| * |f j z| * |∫ ω, ξ y ω * ξ z ω ∂Q| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun z _ => by rw [abs_mul, abs_mul]))
    refine (add_le_add b1 b2).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hG y z) (by positivity)

/-! ### Numbers -/

/-- All pairs bounded by the same number. -/
theorem nw_W_le {G : Sym2 ι → ℝ} {M : ℝ} (h0 : ∀ e, 0 ≤ G e) {I : Finset ι} (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → G s(i, j) ≤ M) :
    nw_W G I ≤ if Even I.card then ((I.card - 1).doubleFactorial : ℝ) * M ^ (I.card / 2) else 0 := by
  rw [← nw_W_const M I]
  refine sum_le_sum fun R hR => prod_le_prod₀ (fun e _ => h0 e) fun e he => ?_
  obtain ⟨a1, a2, -⟩ := nw_mem.1 hR
  have a1 := a1 e he
  have a2 := a2 e he
  induction e using Sym2.ind with
  | _ a b => exact h a (a1 a (Sym2.mem_mk_left a b)) b (a1 b (Sym2.mem_mk_right a b)) (by simpa using a2)

omit [DecidableEq ι] in
/-- **Moments of one field** `χ = ∑ a(x) φ_x + ξ`: `|E χ^(2m)| ≤ (2m-1)!! M^m`, `M ≥ ∑ |a| G |a| + E ξ²`. For odd powers the moment vanishes. -/
theorem nw_local_mom {ξ : Ω' → ℝ} (hφ : nw_New P φ) (hξ : nw_Wick Q fun _ : ℕ => ξ) (s : Finset S) (a : S → ℝ) {M : ℝ}
    (hM : ∑ x ∈ s, ∑ y ∈ s, |a x| * |a y| * ∫ ω, φ x ω * φ y ω ∂P + |∫ ω, ξ ω * ξ ω ∂Q| ≤ M) (n : ℕ) :
    |∫ ω, (∑ x ∈ s, a x * φ x ω.1 + ξ ω.2) ^ n ∂P.prod Q| ≤ if Even n then ((n - 1).doubleFactorial : ℝ) * M ^ (n / 2) else 0 := by
  have h := nw_local hφ hξ (fun _ => s) (fun _ => a) (G := fun _ => M) (fun _ _ => hM) (range n)
  rw [nw_W_const, card_range] at h
  simpa using h

/-! ### Two groups of fields -/

/-- `α^p β^q` for even numbers, `m α^(p-1) β^(q-1)` for odd ones. -/
noncomputable def nw_k (α β m : ℝ) (p q : ℕ) : ℝ := if Even p ∧ Even q then α ^ p * β ^ q else if Odd p ∧ Odd q then m * (α ^ (p - 1) * β ^ (q - 1)) else 0

variable {α β m : ℝ}

lemma nw_k_nonneg (a0 : 0 ≤ α) (b0 : 0 ≤ β) (m0 : 0 ≤ m) (p q : ℕ) : 0 ≤ nw_k α β m p q := by unfold nw_k; split_ifs <;> positivity

lemma nw_k_sym (p q : ℕ) : nw_k α β m p q = nw_k β α m q p := by
  unfold nw_k; simp only [and_comm (a := Even p), and_comm (a := Odd p), mul_comm (α ^ _)]

lemma nw_k_two (p q : ℕ) : α ^ 2 * nw_k α β m p q = nw_k α β m (p + 2) q := by
  unfold nw_k
  have e1 : Even (p + 2) ↔ Even p := by simp [Nat.even_add]
  have e2 : Odd (p + 2) ↔ Odd p := by rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, e1]
  simp only [e1, e2]
  split_ifs with h1 h2
  · ring
  · obtain ⟨j, rfl⟩ := h2.1
    rw [show 2 * j + 1 + 2 - 1 = 2 * j + 2 by omega, show 2 * j + 1 - 1 = 2 * j by omega]; ring
  · simp

lemma nw_k_one (a0 : 0 ≤ α) (b0 : 0 ≤ β) (m0 : 0 ≤ m) (h : m ≤ α * β) (p q : ℕ) : m * nw_k α β m p q ≤ nw_k α β m (p + 1) (q + 1) := by
  unfold nw_k
  have e1 : ∀ p, Even (p + 1) ↔ Odd p := fun p => by rw [Nat.even_add_one, Nat.not_even_iff_odd]
  have e2 : ∀ p, Odd (p + 1) ↔ Even p := fun p => by rw [← Nat.not_even_iff_odd, e1, Nat.not_odd_iff_even]
  simp only [e1, e2, Nat.add_sub_cancel]
  by_cases h1 : Even p ∧ Even q
  · have : ¬ (Odd p ∧ Odd q) := fun k => Nat.not_even_iff_odd.2 k.1 h1.1
    simp [h1, this]
  · by_cases h2 : Odd p ∧ Odd q
    · simp only [h1, h2, and_self, ite_true, ite_false]
      obtain ⟨i, rfl⟩ := h2.1
      obtain ⟨j, rfl⟩ := h2.2
      simp only [Nat.add_sub_cancel]
      calc m * (m * (α ^ (2 * i) * β ^ (2 * j))) = m * m * (α ^ (2 * i) * β ^ (2 * j)) := by ring
        _ ≤ (α * β) * (α * β) * (α ^ (2 * i) * β ^ (2 * j)) := mul_le_mul_of_nonneg_right (mul_le_mul h h m0 (by positivity)) (by positivity)
        _ = _ := by ring
    · simp [h1, h2]

/-- **Two groups of fields** (`A` and its complement), with pairs at most `α²`, `β²` inside the groups and `m ≤ αβ` between them.
If both groups have an odd number of elements, one factor `m` can be extracted. -/
theorem nw_W_cross {G : Sym2 ι → ℝ} (h0 : ∀ e, 0 ≤ G e) (a0 : 0 ≤ α) (b0 : 0 ≤ β) (m0 : 0 ≤ m) (hm : m ≤ α * β) (A : ι → Prop) [DecidablePred A]
    (hA : ∀ i j, A i → A j → G s(i, j) ≤ α ^ 2) (hB : ∀ i j, ¬ A i → ¬ A j → G s(i, j) ≤ β ^ 2) (hAB : ∀ i j, A i → ¬ A j → G s(i, j) ≤ m) (I : Finset ι) :
    nw_W G I ≤ ((I.card - 1).doubleFactorial : ℝ) * nw_k α β m #{i ∈ I | A i} #{i ∈ I | ¬ A i} := by
  induction c : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [card_empty] at c; subst c; simp [nw_W_empty, nw_k]
    set k := nw_k α β m #{i ∈ I | A i} #{i ∈ I | ¬ A i} with hk
    have c3 := card_pos.2 ⟨x, hx⟩
    have c2 := card_erase_of_mem hx
    have k0 : 0 ≤ k := nw_k_nonneg a0 b0 m0 _ _
    have key : ∀ i ∈ I.erase x, G s(x, i) * nw_W G ((I.erase x).erase i) ≤ ((n - 2 - 1).doubleFactorial : ℝ) * k := fun i hi => by
      have c1 := card_erase_of_mem hi
      have c0 := card_pos.2 ⟨i, hi⟩
      have q := ih (n - 2) (by omega) ((I.erase x).erase i) (by omega)
      have ne := (mem_erase.1 hi).1
      have hi' := (mem_erase.1 hi).2
      have d0 : (0 : ℝ) ≤ ((n - 2 - 1).doubleFactorial : ℝ) := Nat.cast_nonneg _
      refine (mul_le_mul_of_nonneg_left q (h0 _)).trans ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ d0
      -- the numbers of elements
      have num : ∀ (B : ι → Prop) [DecidablePred B], #{j ∈ I | B j} = #{j ∈ (I.erase x).erase i | B j} + (if B x then 1 else 0) + if B i then 1 else 0 := fun B _ => by
        conv_lhs => rw [← insert_erase hx, ← insert_erase hi]
        have n1 : i ∉ (I.erase x).erase i := notMem_erase _ _
        have n2 : x ∉ insert i ((I.erase x).erase i) := by rw [insert_erase hi]; exact notMem_erase _ _
        rw [filter_insert, filter_insert]
        split_ifs <;> simp [card_insert_of_notMem, ne, Ne.symm ne]
      have k1 := nw_k_nonneg a0 b0 m0 #{j ∈ (I.erase x).erase i | A j} #{j ∈ (I.erase x).erase i | ¬ A j}
      rw [hk, num A, num fun j => ¬ A j]
      by_cases ax : A x <;> by_cases ai : A i <;> simp only [ax, ai, not_true, not_false_iff, ite_true, ite_false, add_zero]
      · exact (mul_le_mul_of_nonneg_right (hA _ _ ax ai) k1).trans_eq (nw_k_two _ _)
      · exact (mul_le_mul_of_nonneg_right (hAB _ _ ax ai) k1).trans (nw_k_one a0 b0 m0 hm _ _)
      · rw [Sym2.eq_swap]
        exact (mul_le_mul_of_nonneg_right (hAB _ _ ai ax) k1).trans (nw_k_one a0 b0 m0 hm _ _)
      · rw [nw_k_sym (α := α), nw_k_sym (α := α)]
        rw [nw_k_sym (α := α)] at k1
        exact (mul_le_mul_of_nonneg_right (hB _ _ ax ai) k1).trans_eq (nw_k_two _ _)
    have W : nw_W G I = ∑ i ∈ I.erase x, G s(x, i) * nw_W G ((I.erase x).erase i) := by
      conv_lhs => rw [← insert_erase hx]
      exact nw_W_insert G (notMem_erase x I)
    rw [W]
    refine (sum_le_sum key).trans ?_
    rw [sum_const, nsmul_eq_mul, c2, c, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ k0
    rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      · simp
      · simp
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
      rw [show j + 3 - 1 = j + 1 + 1 by omega, show j + 3 - 2 - 1 = j by omega, Nat.doubleFactorial_add_two]
      exact (Nat.cast_mul (α := ℝ) _ _).symm.le

end Rg
