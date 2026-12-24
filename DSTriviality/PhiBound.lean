module

public import DSTriviality.MassStep
public import DSTriviality.UnifFacts
public import DSTriviality.TileB

/-!
# The exit kernel of a cube has mass close to one at small coupling

`ph_bound`: there are constants `C` and `c` for all critical `φ⁴` models such that `ph j ≤ 1 + C (l/J²) (1 + log (1 + j))` for all `j ≤ L`, if `(l/J²) (1 + log (1 + L))² ≤ c`.
The proof is by induction on `j`.  The sums over a cube that appear in `mass_le` are bounded with explicit supersolutions for the one-step inequality `step_up` (`maxp`): a quadratic function for the mass seen from other points
(`mB_le`), and the logarithm of the distance to a face (`log_sum`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Exit

open Current Flat
open Spin (Law gV gInf)
open GS (nphi nphi_law)

variable {l mu : ℝ} {J : ℝ≥0}

/-- What is used of the infrared bound. -/
structure IR (l mu : ℝ) (J : ℝ≥0) (C : ℝ) : Prop where
  one : 1 ≤ C
  zero : g0 l mu J 0 ≤ C
  far : ∀ v, v ≠ 0 → g0 l mu J v ≤ C / (nrm v : ℝ) ^ 2
  sum : ∀ r : ℕ, 1 ≤ r → ∑ v ∈ zb r, g0 l mu J v ≤ C * (r : ℝ) ^ 2

theorem ir_unif : ∃ C : ℝ, ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C := by
  obtain ⟨C₁, _, _, _, _, _, _, hC, -, -, -, F⟩ := facts_unif
  have c1 := FlatTriviality.one_cSl
  refine ⟨max 1 (max C₁ (cSl * (81 * C₁))), fun {l} hl mu => ?_⟩
  have f := F (nphi_law (mu := mu) hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu)
  have low := FlatTriviality.low_from (nphi_law (mu := mu) hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (bdd_phi hl mu) f.C1' le_rfl
  have m1 : C₁ ≤ max 1 (max C₁ (cSl * (81 * C₁))) := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨le_max_left _ _, f.C1'.trans m1, fun v hv => (f.C1 v hv).trans (div_le_div_of_nonneg_right m1 (sq_nonneg _)), fun r hr => ?_⟩
  have := low.chi r hr
  unfold chiB at this
  rw [mul_sum] at this
  exact this.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _))

/-! ### A maximum principle -/

section
variable (hl : 0 < l)
include hl

/-- A strict supersolution of the one-step inequality is an upper bound. -/
theorem maxp {V : Finset Z4} {u w a : Z4 → ℝ} {R : Z4 → ℕ} (w0 : ∀ x ∈ V, 0 < w x) (a0 : ∀ x ∈ V, 0 ≤ a x)
    (o : ∀ x ∈ V, ∀ z, nrm z = R x → z + x ∉ V → 0 ≤ w (z + x) ∧ u (z + x) ≤ w (z + x))
    (h : ∀ x ∈ V, u x ≤ a x + ∑ z ∈ zb (R x), E l mu J (R x) z * u (z + x))
    (k : ∀ x ∈ V, a x + ∑ z ∈ zb (R x), E l mu J (R x) z * w (z + x) < w x) : ∀ x ∈ V, u x ≤ w x := by
  intro x₀ hx₀
  obtain ⟨x, hx, mx⟩ := exists_max_image V (fun x => u x / w x) ⟨x₀, hx₀⟩
  set K := u x / w x with hK
  by_cases K1 : K ≤ 1
  · exact (div_le_one (w0 _ hx₀)).1 ((mx x₀ hx₀).trans K1)
  exfalso
  have K1 := not_le.1 K1
  have st : ∑ z ∈ zb (R x), E l mu J (R x) z * u (z + x) ≤ K * ∑ z ∈ zb (R x), E l mu J (R x) z * w (z + x) := by
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    by_cases e : E l mu J (R x) z = 0
    · rw [e]; simp
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (E_nn hl _ _)
    by_cases m : z + x ∈ V
    · exact (div_le_iff₀ (w0 _ m)).1 (mx _ m)
    · obtain ⟨p, q⟩ := o x hx z (E_supp e) m
      exact q.trans (le_mul_of_one_le_left p K1.le)
  have e : u x = K * w x := by rw [hK, div_mul_cancel₀ _ (w0 x hx).ne']
  have h1 := h x hx
  have h2 := mul_lt_mul_of_pos_left (k x hx) (zero_lt_one.trans K1)
  have h3 : a x ≤ K * a x := le_mul_of_one_le_left (a0 x hx) K1.le
  rw [mul_add] at h2
  linarith

/-! ### Faces and quadratic functions -/

lemma face_le {r : ℕ} (i : Fin 4) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : ph l mu J r / 8 ≤ ∑ z ∈ zb r, E l mu J r z * (if z i = σ * r then 1 else 0) := by
  set f : Fin 4 → ℤ → ℝ := fun i σ => ∑ z ∈ zb r, E l mu J r z * (if z i = σ * r then 1 else 0) with hf
  have neg : ∀ i σ, f i (-σ) = f i σ := fun i σ => by
    have := sum_flip (l := l) (mu := mu) (J := J) hl i r fun z => if z i = σ * r then (1 : ℝ) else 0
    simp only [hf]
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    rw [flip_ap, ite_eq_left rfl]
    congr 1
    exact if_congr ⟨fun h => by rw [h]; ring, fun h => by linarith⟩ rfl rfl
  have prm' : ∀ i j σ, f i σ = f j σ := fun i j σ => by
    have := sum_prm (l := l) (mu := mu) (J := J) hl (Equiv.swap i j) r fun z => if z j = σ * r then (1 : ℝ) else 0
    simp only [hf]
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    change _ = _ * if z (Equiv.swap i j j) = σ * r then (1 : ℝ) else 0
    rw [Equiv.swap_apply_right]
  have cov : ph l mu J r ≤ ∑ j, (f j 1 + f j (-1)) := by
    simp only [hf, ← sum_add_distrib]
    rw [sum_comm]
    unfold ph
    refine sum_le_sum fun z _ => ?_
    by_cases e : E l mu J r z = 0
    · simp [e]
    simp only [← mul_add, ← mul_sum]
    refine le_mul_of_one_le_right (E_nn hl r z) ?_
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup univ univ_nonempty fun i => (z i).natAbs
    have e' : (z j).natAbs = r := by rw [← hj]; exact E_supp e
    refine le_trans ?_ (single_le_sum (f := fun j => ((if z j = 1 * r then (1 : ℝ) else 0) + if z j = -1 * r then 1 else 0)) (fun _ _ => by positivity) (mem_univ j))
    rcases Int.natAbs_eq (z j) with q | q <;> rw [e'] at q
    · rw [ite_eq_left (show z j = 1 * r by rw [one_mul]; exact q)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_left (show z j = -1 * r by rw [neg_one_mul]; exact q)]
      exact le_add_of_nonneg_left (by positivity)
  have : ∑ j, (f j 1 + f j (-1)) = 8 * f i 1 := by
    rw [sum_congr rfl fun j _ => by rw [neg j 1, prm' j i 1], sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [this] at cov
  change _ ≤ f i σ
  rcases hσ with rfl | rfl
  · linarith
  · rw [neg i 1]; linarith

lemma quad (x : Z4) (r : ℕ) : ∑ z ∈ zb r, E l mu J r z * ∑ i, ((z + x) i : ℝ) ^ 2 = mo l mu J r + ph l mu J r * ∑ i, (x i : ℝ) ^ 2 := by
  have odd : ∀ i, ∑ z ∈ zb r, E l mu J r z * (z i : ℝ) = 0 := fun i => sum_odd hl i r fun z => by rw [flip_ap, ite_eq_left rfl]; push_cast; ring
  have e : ∀ z : Z4, E l mu J r z * ∑ i, ((z + x) i : ℝ) ^ 2 = E l mu J r z * ∑ i, (z i : ℝ) ^ 2 + ∑ i, 2 * (x i : ℝ) * (E l mu J r z * (z i : ℝ)) + E l mu J r z * ∑ i, (x i : ℝ) ^ 2 := fun z => by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.add_apply]; push_cast; ring
  rw [sum_congr rfl fun z _ => e z, sum_add_distrib, sum_add_distrib, sum_comm (s := zb r) (t := univ)]
  simp only [← mul_sum, odd, mul_zero, sum_const_zero, add_zero, ← sum_mul]
  rfl

omit hl in
lemma sq_nrm (y : Z4) : ∑ i, (y i : ℝ) ^ 2 ≤ 4 * (nrm y : ℝ) ^ 2 := by
  have : ∀ i, (y i : ℝ) ^ 2 ≤ (nrm y : ℝ) ^ 2 := fun i => by
    have h : ((y i).natAbs : ℝ) ≤ nrm y := by exact_mod_cast le_nrm y i
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine (sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-! ### The mass seen from other points of the cube -/

omit hl in
lemma mB_out {S W : Finset Z4} {x : Z4} (h : x ∉ S) : mB l mu J S W x = 0 := by
  unfold mB ex
  refine sum_eq_zero fun z _ => ?_
  split_ifs
  · rfl
  · exact sum_eq_zero fun u _ => by rw [gg_out (Or.inl h)]; simp

omit hl in
lemma step_alg (V Z : Finset Z4) (e a : Z4 → ℝ) (g : Z4 → Z4 → ℝ) (F : Z4 → ℝ) :
    ∑ v ∈ V, (a v + ∑ z ∈ Z, e z * g z v) * F v = ∑ v ∈ V, a v * F v + ∑ z ∈ Z, e z * ∑ v ∈ V, g z v * F v := by
  simp only [add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- One step for the exit kernel of a finite set summed against a function. -/
lemma ex_step (J0 : 0 < J) {B W : Finset Z4} {x : Z4} {r : ℕ} (hr : 0 < r) (hx : cu x r ⊆ B) {F : Z4 → ℝ} (F0 : ∀ z, 0 ≤ F z) :
    ∑ z ∈ W, ex l mu J B x z * F z ≤ ∑ w ∈ zb r, E l mu J r w * (if w + x ∈ B then ∑ z ∈ W, ex l mu J B (w + x) z * F z else F (w + x)) := by
  have xB : x ∈ B := hx (mem_cu.2 (by rw [sub_self, nrm_zero]; exact hr))
  -- the walks that leave the small cube and the large one in the same step
  have one : ∀ z, z ∉ B → ex l mu J B x z ≤ ex l mu J (cu x r) x z + ∑ w ∈ zb r, E l mu J r w * ex l mu J B (w + x) z := fun z hz => by
    classical
    have zc : z ∉ cu x r := fun h => hz (hx h)
    unfold ex
    simp only [ite_eq_right hz, ite_eq_right zc]
    have e : ∑ u ∈ cu x r, (if Spin.nn u z then gg l mu J (cu x r) x u else 0) = ∑ u ∈ B, if Spin.nn u z then gg l mu J (cu x r) x u else 0 :=
      sum_subset hx fun u _ hu => by rw [gg_out (Or.inr hu)]; simp
    rw [e]
    simp only [mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    by_cases n : Spin.nn u z
    · simp only [ite_eq_left n]; exact step_up hl J0 B xB hr u
    · simp only [ite_eq_right n, mul_zero, sum_const_zero, add_zero, le_refl]
  have s1 : ∀ y, ∑ z ∈ W, ex l mu J B y z * F z = ∑ z ∈ W \ B, ex l mu J B y z * F z := fun y =>
    (sum_subset sdiff_subset fun z hz h => by
      have : z ∈ B := by by_contra c; exact h (mem_sdiff.2 ⟨hz, c⟩)
      unfold ex; rw [ite_eq_left this, zero_mul]).symm
  have s2 : ∑ z ∈ W \ B, ex l mu J (cu x r) x z * F z ≤ ∑ w ∈ zb r, E l mu J r w * if w + x ∈ B then 0 else F (w + x) := by
    have e : ∑ w ∈ zb r, E l mu J r w * (if w + x ∈ B then 0 else F (w + x)) = ∑ z ∈ (zb r).map (Equiv.addRight x).toEmbedding, ex l mu J (cu x r) x z * if z ∈ B then 0 else F z := by
      rw [sum_map]
      refine sum_congr rfl fun z _ => ?_
      change _ = ex l mu J (cu x r) x (z + x) * if z + x ∈ B then 0 else F (z + x)
      rw [ex_cu hl]
    have f : ∑ z ∈ W \ B, ex l mu J (cu x r) x z * F z = ∑ z ∈ W \ B, ex l mu J (cu x r) x z * if z ∈ B then 0 else F z :=
      sum_congr rfl fun z hz => by rw [ite_eq_right (mem_sdiff.1 hz).2]
    rw [e, f, ← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => mul_nonneg (ex_nn hl _ _ _) (by split_ifs; exacts [le_rfl, F0 z])
    have h := left_ne_zero_of_mul (mem_filter.1 hz).2
    rw [← sub_add_cancel z x, ex_cu hl] at h
    exact Finset.mem_map.2 ⟨z - x, mem_zb.2 (E_supp h).le, by simp⟩
  rw [s1]
  refine (sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (one z (mem_sdiff.1 hz).2) (F0 z)).trans ?_
  rw [step_alg]
  refine (add_le_add_left s2 _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (E_nn hl _ _)
  split_ifs with k
  · rw [zero_add, s1]
  · refine le_of_eq ?_
    rw [sum_eq_zero fun z _ => ?_, add_zero]
    have : ex l mu J B (w + x) z = 0 := by
      unfold ex; split_ifs
      · rfl
      · exact sum_eq_zero fun u _ => by rw [gg_out (Or.inl k)]; simp
    rw [this, zero_mul]

lemma mB_step (J0 : 0 < J) {B W : Finset Z4} {x : Z4} {r : ℕ} (hr : 0 < r) (hx : cu x r ⊆ B) :
    mB l mu J B W x ≤ ∑ w ∈ zb r, E l mu J r w * (if w + x ∈ B then mB l mu J B W (w + x) else 1) := by
  have := ex_step (mu := mu) hl J0 (W := W) hr hx (F := fun _ => 1) fun _ => zero_le_one
  simp only [mul_one] at this
  exact this

/-- The quadratic supersolution in a cube. -/
noncomputable def qs (j : ℕ) (y : Z4) : ℝ := if y ∈ bl j then 8 - (∑ i, (y i : ℝ) ^ 2) / (j : ℝ) ^ 2 else 1

/-- The radius used at a point of the cube. -/
def rad (j : ℕ) (x : Z4) : ℕ := min (j - nrm x) ((j + 1) / 2)

omit hl in
lemma rad_sub {j : ℕ} {x : Z4} (hx : x ∈ bl j) : 0 < rad j x ∧ 2 * rad j x ≤ j + 1 ∧ cu x (rad j x) ⊆ bl j := by
  have := mem_bl.1 hx
  refine ⟨by unfold rad; omega, by unfold rad; omega, fun y hy => mem_bl.2 ?_⟩
  have := mem_cu.1 hy
  have := le_nrm_sub y x
  unfold rad at *; omega

omit hl in
lemma qs_bd {j : ℕ} (hj : 0 < j) (y : Z4) : qs j y ≤ 8 ∧ (y ∈ bl j → 4 ≤ qs j y) := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have p : 0 ≤ (∑ i, (y i : ℝ) ^ 2) / (j : ℝ) ^ 2 := by positivity
  unfold qs
  refine ⟨by split_ifs <;> linarith, fun h => ?_⟩
  rw [ite_eq_left h]
  have h1 := sq_nrm y
  have h2 : (nrm y : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (mem_bl.1 h).le) 2
  have : (∑ i, (y i : ℝ) ^ 2) / (j : ℝ) ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

lemma qs_super {j : ℕ} (hj : 0 < j) {x : Z4} (hx : x ∈ bl j) (P : 1 ≤ ph l mu J (rad j x) ∧ ph l mu J (rad j x) ≤ 1 + 1 / 64) :
    ∑ z ∈ zb (rad j x), E l mu J (rad j x) z * qs j (z + x) + 1 / 8 ≤ qs j x := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  set q : Z4 → ℝ := fun y => 8 - (∑ i, (y i : ℝ) ^ 2) / (j : ℝ) ^ 2 with hq
  have q4 : ∀ y, nrm y ≤ j → 4 ≤ q y := fun y hy => by
    have h1 := sq_nrm y
    have h2 : (nrm y : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hy) 2
    have : (∑ i, (y i : ℝ) ^ 2) / (j : ℝ) ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    simp only [hq]; linarith
  have near : ∀ z, nrm z ≤ rad j x → nrm (z + x) ≤ j := fun z hz => by
    have := nrm_sub_le z (-x); rw [sub_neg_eq_add, show nrm (-x) = nrm x by unfold nrm; simp] at this
    have := mem_bl.1 hx
    unfold rad at hz; omega
  obtain ⟨p1, p2⟩ := P
  obtain ⟨r0, -, -⟩ := rad_sub hx
  have hr : rad j x = min (j - nrm x) ((j + 1) / 2) := rfl
  set r := rad j x
  have up : ∀ z ∈ zb r, E l mu J r z * qs j (z + x) ≤ E l mu J r z * q (z + x) - 3 * (E l mu J r z * if z + x ∈ bl j then 0 else 1) := fun z hz => by
    have h4 := q4 _ (near z (mem_zb.1 hz))
    have e : E l mu J r z * q (z + x) - 3 * (E l mu J r z * if z + x ∈ bl j then 0 else 1) = E l mu J r z * (q (z + x) - 3 * if z + x ∈ bl j then 0 else 1) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (E_nn hl _ _)
    unfold qs; split_ifs
    · simp only [hq]; linarith
    · linarith
  have sq : ∑ z ∈ zb r, E l mu J r z * q (z + x) = 8 * ph l mu J r - (mo l mu J r + ph l mu J r * ∑ i, (x i : ℝ) ^ 2) / (j : ℝ) ^ 2 := by
    rw [← quad hl x r]
    simp only [hq, mul_sub, sum_sub_distrib, sum_div, mul_div_assoc, ph]
    rw [← sum_mul, mul_comm]
  have X0 : 0 ≤ (∑ i, (x i : ℝ) ^ 2) / (j : ℝ) ^ 2 := by positivity
  set O := ∑ z ∈ zb r, E l mu J r z * if z + x ∈ bl j then (0 : ℝ) else 1 with hO
  have O0 : 0 ≤ O := sum_nonneg fun z _ => mul_nonneg (E_nn hl _ _) (by split_ifs <;> norm_num)
  have tot : ∑ z ∈ zb r, E l mu J r z * qs j (z + x) ≤ 8 * ph l mu J r - (mo l mu J r + ph l mu J r * ∑ i, (x i : ℝ) ^ 2) / (j : ℝ) ^ 2 - 3 * O := by
    rw [← sq, hO, mul_sum, ← sum_sub_distrib]; exact sum_le_sum up
  have sp : (mo l mu J r + ph l mu J r * ∑ i, (x i : ℝ) ^ 2) / (j : ℝ) ^ 2 = mo l mu J r / (j : ℝ) ^ 2 + ph l mu J r * ((∑ i, (x i : ℝ) ^ 2) / (j : ℝ) ^ 2) := by ring
  have mr := mo_ge (l := l) (mu := mu) (J := J) hl r
  have m0 : 0 ≤ mo l mu J r / (j : ℝ) ^ 2 := div_nonneg (le_trans (by positivity) mr) (by positivity)
  have gain : 1 / 4 ≤ mo l mu J r / (j : ℝ) ^ 2 + 3 * O := by
    by_cases c : j - nrm x ≤ (j + 1) / 2
    · -- a face is outside
      have re : r = j - nrm x := by rw [hr]; exact min_eq_left c
      have xj := mem_bl.1 hx
      obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty fun i => (x i).natAbs
      change nrm x = _ at hi
      obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ x i = σ * nrm x := by
        rcases Int.natAbs_eq (x i) with q | q
        · exact ⟨1, Or.inl rfl, by rw [hi, one_mul]; exact q⟩
        · exact ⟨-1, Or.inr rfl, by rw [hi, neg_one_mul]; exact q⟩
      have F := face_le (l := l) (mu := mu) (J := J) hl (r := r) i hσ
      have FO : ∑ z ∈ zb r, E l mu J r z * (if z i = σ * r then (1 : ℝ) else 0) ≤ O := sum_le_sum fun z _ => by
        refine mul_le_mul_of_nonneg_left ?_ (E_nn hl _ _)
        split_ifs with a b b
        · exfalso
          have t := (le_nrm (z + x) i).trans_lt (mem_bl.1 b)
          rw [Pi.add_apply, a, hs, ← mul_add] at t
          have : ((r : ℤ) + nrm x) = j := by omega
          rw [this] at t
          rcases hσ with rfl | rfl <;> simp at t
        · exact le_rfl
        · exact le_rfl
        · exact zero_le_one
      linarith
    · have re : r = (j + 1) / 2 := by rw [hr]; exact min_eq_right (by omega)
      have h2 : (j : ℝ) ≤ 2 * r := by exact_mod_cast (by omega : j ≤ 2 * r)
      have : 1 / 4 ≤ mo l mu J r / (j : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : (r : ℝ) ^ 2 * 1 ≤ (r : ℝ) ^ 2 * ph l mu J r := by gcongr
        nlinarith
      linarith
  rw [sp] at tot
  have := le_mul_of_one_le_left X0 p1
  have ex : qs j x = 8 - (∑ i, (x i : ℝ) ^ 2) / (j : ℝ) ^ 2 := by unfold qs; exact ite_eq_left hx
  rw [ex]
  linarith

/-- **The mass is bounded, seen from any point of the cube.** -/
theorem mB_le (J0 : 0 < J) {j : ℕ} (hj : 0 < j) (P : ∀ r, 0 < r → 2 * r ≤ j + 1 → 1 ≤ ph l mu J r ∧ ph l mu J r ≤ 1 + 1 / 64) : ∀ x ∈ bl j, mB l mu J (bl j) (zb j) x ≤ 8 := by
  set u : Z4 → ℝ := fun y => if y ∈ bl j then mB l mu J (bl j) (zb j) y else 1 with hu
  have key := maxp (l := l) (mu := mu) (J := J) hl (V := bl j) (u := u) (w := qs j) (a := fun _ => 0) (R := rad j)
    (fun x hx => by linarith [(qs_bd hj x).2 hx]) (fun _ _ => le_rfl)
    (fun x _ z _ h => by simp only [hu, qs, ite_eq_right h]; exact ⟨zero_le_one, le_rfl⟩) (fun x hx => ?_) fun x hx => ?_
  · intro x hx
    have := key x hx
    simp only [hu, ite_eq_left hx] at this
    exact this.trans (qs_bd hj x).1
  · obtain ⟨r0, -, s⟩ := rad_sub hx
    simp only [hu, ite_eq_left hx, zero_add]
    exact mB_step hl J0 r0 s
  · obtain ⟨r0, r1, -⟩ := rad_sub hx
    have := qs_super (mu := mu) (J := J) hl hj hx (P _ r0 r1)
    linarith

/-! ### The logarithm of the distance to a face -/

omit hl in
/-- The height over a plane. -/
def ht (i : Fin 4) (σ c : ℤ) (y : Z4) : ℤ := c + σ * y i

omit hl in
lemma ht_add (i : Fin 4) (σ c : ℤ) (z x : Z4) : ht i σ c (z + x) = ht i σ c x + σ * z i := by unfold ht; rw [Pi.add_apply]; ring

lemma cube_sum {C : ℝ} (I : IR l mu J C) {r : ℕ} (hr : 0 < r) (x : Z4) : ∑ v ∈ cu x r, gg l mu J (cu x r) x v ≤ C * (r : ℝ) ^ 2 := by
  have e : ∑ v ∈ cu x r, gg l mu J (cu x r) x v = ∑ w ∈ bl r, gg l mu J (bl r) 0 w := by
    conv_lhs => rw [show cu x r = (bl r).map (Equiv.addRight x).toEmbedding from rfl, sum_map]
    exact sum_congr rfl fun w _ => by simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight]; exact gg_cu hl x r w
  rw [e]
  refine le_trans ?_ (I.sum r hr)
  refine (sum_le_sum fun w _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : bl r ⊆ zb r) fun w _ _ => g0_nn hl w)
  have := gg_le (mu := mu) (J := J) hl (bl r) 0 w
  rwa [zero_sub, g0_neg hl] at this

/-- The part of a sum inside one cube. -/
lemma first_le {C : ℝ} (I : IR l mu J C) {V : Finset Z4} {r : ℕ} (hr : 0 < r) (x : Z4) {F : Z4 → ℝ} {M : ℝ} (M0 : 0 ≤ M) (hF : ∀ v ∈ V, v ∈ cu x r → F v ≤ M) :
    ∑ v ∈ V, gg l mu J (cu x r) x v * F v ≤ M * (C * (r : ℝ) ^ 2) := by
  have a : ∀ v ∈ V, gg l mu J (cu x r) x v * F v ≤ gg l mu J (cu x r) x v * M := fun v hv => by
    by_cases h : v ∈ cu x r
    · exact mul_le_mul_of_nonneg_left (hF v hv h) (gg_nn hl _ _ _)
    · rw [gg_out (Or.inr h)]; simp
  refine (sum_le_sum a).trans ?_
  rw [← sum_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (cube_sum hl I hr x)) M0
  rw [← sum_filter_ne_zero]
  exact sum_le_sum_of_subset_of_nonneg (fun v hv => by by_contra c; exact (mem_filter.1 hv).2 (gg_out (Or.inr c))) fun _ _ _ => gg_nn hl _ _ _

/-- One step for a sum of the two-point function against a function. -/
lemma sum_step (J0 : 0 < J) {V : Finset Z4} {x : Z4} (hx : x ∈ V) {r : ℕ} (hr : 0 < r) {F : Z4 → ℝ} (F0 : ∀ v ∈ V, 0 ≤ F v) :
    ∑ v ∈ V, gg l mu J V x v * F v ≤ ∑ v ∈ V, gg l mu J (cu x r) x v * F v + ∑ z ∈ zb r, E l mu J r z * ∑ v ∈ V, gg l mu J V (z + x) v * F v := by
  refine (sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (step_up hl J0 V hx hr v) (F0 v hv)).trans (le_of_eq ?_)
  exact step_alg V (zb r) (E l mu J r) (gg l mu J (cu x r) x) (fun z v => gg l mu J V (z + x) v) F

omit hl in
lemma log_pair {H t : ℝ} (h1 : 0 < H + t) (h2 : 0 < H - t) (H0 : 0 < H) : Real.log (H + t) + Real.log (H - t) ≤ 2 * Real.log H - t ^ 2 / H ^ 2 := by
  rw [← Real.log_mul h1.ne' h2.ne']
  have e : (H + t) * (H - t) = H ^ 2 * (1 - t ^ 2 / H ^ 2) := by field_simp; ring
  have p : 0 < 1 - t ^ 2 / H ^ 2 := by
    have : 0 < H ^ 2 * (1 - t ^ 2 / H ^ 2) := by rw [← e]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  rw [e, Real.log_mul (by positivity) p.ne', Real.log_pow]
  have := Real.log_le_sub_one_of_pos p
  push_cast; linarith

/-- The logarithm is a supersolution, with a gain that does not depend on the scale. -/
lemma log_exit {i : Fin 4} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {r : ℕ} {H : ℝ} (hH : (r : ℝ) < H) :
    ∑ z ∈ zb r, E l mu J r z * Real.log (H + (σ * z i : ℤ)) ≤ ph l mu J r * Real.log H - mo l mu J r / 8 / H ^ 2 := by
  have H0 : 0 < H := (Nat.cast_nonneg r).trans_lt hH
  have s2 : (σ : ℝ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have fl := sum_flip (l := l) (mu := mu) (J := J) hl i r fun z => Real.log (H + (σ * z i : ℤ))
  have two : 2 * ∑ z ∈ zb r, E l mu J r z * Real.log (H + (σ * z i : ℤ)) ≤ ∑ z ∈ zb r, (E l mu J r z * (2 * Real.log H) - E l mu J r z * (z i : ℝ) ^ 2 / H ^ 2) := by
    rw [two_mul]; nth_rw 2 [← fl]
    rw [← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have b : |(z i : ℝ)| ≤ r := by
      have h : ((z i).natAbs : ℝ) ≤ r := by exact_mod_cast (le_nrm z i).trans (mem_zb.1 hz)
      rwa [Nat.cast_natAbs, Int.cast_abs] at h
    have b' : |(σ * z i : ℝ)| < H := by
      rw [abs_mul, show |(σ : ℝ)| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]; exact b.trans_lt hH
    obtain ⟨b1, b2⟩ := abs_lt.1 b'
    have p := log_pair (H := H) (t := σ * z i) (by linarith) (by linarith) H0
    rw [mul_pow, s2, one_mul] at p
    rw [flip_ap, ite_eq_left rfl, ← mul_add, mul_div_assoc, ← mul_sub]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) p) (E_nn hl _ _)
    push_cast
    congr 2; ring
  rw [sum_sub_distrib, ← sum_mul, ← sum_div, mo_one hl] at two
  unfold ph
  have : mo l mu J r / 4 / H ^ 2 = 2 * (mo l mu J r / 8 / H ^ 2) := by ring
  linarith

/-- **The sum of `h⁻²` against the two-point function is at most a logarithm**, `h` the height over a plane. -/
theorem log_sum {C : ℝ} (I : IR l mu J C) (J0 : 0 < J) {V : Finset Z4} {i : Fin 4} {σ c : ℤ} (hσ : σ = 1 ∨ σ = -1) {H : ℕ} (h1 : ∀ y ∈ V, 1 ≤ ht i σ c y) (hH : ∀ y ∈ V, ht i σ c y ≤ H)
    (P : ∀ r : ℕ, 0 < r → 4 * r ≤ H + 3 → 1 ≤ ph l mu J r ∧ (ph l mu J r - 1) * (1 + Real.log (1 + H)) ≤ 1 / 1024) :
    ∀ x ∈ V, ∑ v ∈ V, gg l mu J V x v * ((ht i σ c v : ℝ) ^ 2)⁻¹ ≤ 8192 * C * (1 + Real.log (1 + ht i σ c x)) := by
  have C1 := I.one
  set R : Z4 → ℕ := fun x => ((ht i σ c x + 3) / 4).toNat with hR
  have hR' : ∀ x ∈ V, 0 < R x ∧ (4 * R x : ℤ) ≤ ht i σ c x + 3 ∧ ht i σ c x ≤ 4 * R x ∧ (R x : ℤ) ≤ ht i σ c x := fun x hx => by
    have := h1 x hx; simp only [hR]; omega
  have h1' : ∀ x ∈ V, (1 : ℝ) ≤ ht i σ c x := fun x hx => by exact_mod_cast h1 x hx
  have lg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.log (1 + t) := fun t ht => Real.log_nonneg (by linarith)
  have zi : ∀ (z : Z4) r, nrm z ≤ r → |σ * z i| ≤ (r : ℤ) := fun z r hz => by
    have := (le_nrm z i).trans hz
    rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul, Int.abs_eq_natAbs]; exact_mod_cast this
  refine maxp (l := l) (mu := mu) (J := J) hl (a := fun _ => 4 * C) (R := R) (fun x hx => ?_) (fun _ _ => by positivity) (fun x hx z hz m => ?_) (fun x hx => ?_) fun x hx => ?_
  · have := lg _ (zero_le_one.trans (h1' x hx)); positivity
  · refine ⟨?_, ?_⟩
    · have a := (abs_le.1 (zi z _ hz.le)).1
      have b := (hR' x hx).2.2.2
      have : (0 : ℤ) ≤ ht i σ c (z + x) := by rw [ht_add]; omega
      have := lg (ht i σ c (z + x)) (by exact_mod_cast this)
      positivity
    · have a := (abs_le.1 (zi z _ hz.le)).1
      have b := (hR' x hx).2.2.2
      have : (0 : ℤ) ≤ ht i σ c (z + x) := by rw [ht_add]; omega
      have := lg (ht i σ c (z + x)) (by exact_mod_cast this)
      rw [sum_eq_zero fun v _ => by rw [gg_out (Or.inl m), zero_mul]]
      positivity
  · obtain ⟨r0, r1, r2, r3⟩ := hR' x hx
    refine (sum_step hl J0 hx r0 fun v _ => by positivity).trans (add_le_add_left ?_ _)
    have hp : (0 : ℝ) < ht i σ c x := zero_lt_one.trans_le (h1' x hx)
    have f := first_le hl I (V := V) r0 x (F := fun v => ((ht i σ c v : ℝ) ^ 2)⁻¹) (M := 4 / (ht i σ c x : ℝ) ^ 2) (by positivity) fun v _ hc => by
      have a := (abs_le.1 (zi (v - x) (R x - 1) (by have := mem_cu.1 hc; omega))).1
      have b : ht i σ c v = ht i σ c x + σ * (v - x) i := by rw [← ht_add, sub_add_cancel]
      have d : ht i σ c x ≤ 2 * ht i σ c v := by rw [b]; omega
      have d' : (ht i σ c x : ℝ) ≤ 2 * ht i σ c v := by exact_mod_cast d
      have d0 : (0 : ℝ) < ht i σ c v := by linarith
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine f.trans ?_
    have : ((R x : ℕ) : ℝ) ≤ ht i σ c x := by exact_mod_cast r3
    have k : ((R x : ℕ) : ℝ) ^ 2 ≤ (ht i σ c x : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 4 * C)
    linarith
  · obtain ⟨r0, r1, r2, r3⟩ := hR' x hx
    obtain ⟨p1, p2⟩ := P (R x) r0 (by have := hH x hx; omega)
    have hp := h1' x hx
    set h : ℝ := ((ht i σ c x : ℤ) : ℝ) with hh
    set r := R x
    have rh : (r : ℝ) ≤ h := by rw [hh]; exact_mod_cast r3
    have hr : h ≤ 4 * r := by rw [hh]; exact_mod_cast r2
    have L := log_exit (l := l) (mu := mu) (J := J) hl (i := i) hσ (r := r) (H := 1 + h) (by linarith)
    have e : ∑ z ∈ zb r, E l mu J r z * (8192 * C * (1 + Real.log (1 + (ht i σ c (z + x) : ℝ)))) = 8192 * C * (ph l mu J r + ∑ z ∈ zb r, E l mu J r z * Real.log (1 + h + (σ * z i : ℤ))) := by
      unfold ph
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [ht_add]; push_cast; rw [← hh, ← add_assoc]; ring
    rw [e]
    have mg : 1 / 512 ≤ mo l mu J r / 8 / (1 + h) ^ 2 := by
      have m1 := mo_ge (l := l) (mu := mu) (J := J) hl r
      have r1' : (1 : ℝ) ≤ r := by exact_mod_cast r0
      have : (r : ℝ) ^ 2 * 1 ≤ (r : ℝ) ^ 2 * ph l mu J r := by gcongr
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hHr : h ≤ H := by rw [hh]; exact_mod_cast hH x hx
    have lm : Real.log (1 + h) ≤ Real.log (1 + H) := Real.log_le_log (by linarith) (by linarith)
    have l0 := lg h (by linarith)
    have q : (ph l mu J r - 1) * (1 + Real.log (1 + h)) ≤ 1 / 1024 := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) p2
    have tot : ph l mu J r + ∑ z ∈ zb r, E l mu J r z * Real.log (1 + h + (σ * z i : ℤ)) ≤ 1 + Real.log (1 + h) - 1 / 1024 := by linarith
    have := mul_le_mul_of_nonneg_left tot (by positivity : 0 ≤ 8192 * C)
    linarith

end

end DSTriviality.Exit
