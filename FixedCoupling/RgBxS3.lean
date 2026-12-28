import FixedCoupling.RgBxS2
import FixedCoupling.RgBxTor
import DSTriviality.TorBox
/-!
# Package B-b, part 3: the charts of `bxS_Ch` on the torus and in cubes

`bxS_c x` : the representative of a site of the torus in the cube around the origin.
`bxS_ch_tor`, `bxS_ch_box` : the charts.  `bxS_tor_dec`, `bxS_box_dec` : `bxS_iter` for the two systems.
-/
open MeasureTheory Finset
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat DSTriviality.Current DSTriviality.GS
open DSTriviality.Spin (gV Law)
open FlatTriviality (Tor)

/-- The eight steps. -/
def bxS_st (q : Fin 4 × Bool) : Z4 := Pi.single q.1 (if q.2 then 1 else -1)

lemma bxS_st_nrm (q : Fin 4 × Bool) : nrm (bxS_st q) ≤ 1 := nrm_le.2 fun i => by
  unfold bxS_st
  by_cases h : i = q.1
  · subst h; rw [Pi.single_eq_same]; split_ifs <;> simp
  · rw [Pi.single_eq_of_ne h]; simp

lemma bxS_st_inj : Function.Injective bxS_st := fun p q h => by
  obtain ⟨i, e⟩ := p; obtain ⟨j, f⟩ := q
  have ij : i = j := by
    by_contra k
    have := congrFun h i
    unfold bxS_st at this
    dsimp only at this
    rw [Pi.single_eq_same, Pi.single_eq_of_ne k] at this
    split_ifs at this <;> omega
  subst ij
  have := congrFun h i
  unfold bxS_st at this
  dsimp only at this
  rw [Pi.single_eq_same, Pi.single_eq_same] at this
  cases e <;> cases f <;> simp_all

lemma bxS_nn_st (x y : Z4) : Spin.nn x y ↔ ∃ q, y = x + bxS_st q := by
  constructor
  · rintro ⟨j, h | h, k⟩
    · refine ⟨(j, false), ?_⟩
      ext l; unfold bxS_st
      by_cases e : l = j
      · subst e; simp; omega
      · simp [Pi.single_eq_of_ne e, k l e]
    · refine ⟨(j, true), ?_⟩
      ext l; unfold bxS_st
      by_cases e : l = j
      · subst e; simp; omega
      · simp [Pi.single_eq_of_ne e, k l e]
  · rintro ⟨⟨j, e⟩, rfl⟩
    refine ⟨j, ?_, fun l hl => by unfold bxS_st; simp [Pi.single_eq_of_ne hl]⟩
    cases e <;> simp [bxS_st]

open Classical in
lemma bxS_nn_sum (x y : Z4) : (if Spin.nn x y then (1 : ℝ) else 0) = ∑ q, if y = x + bxS_st q then (1 : ℝ) else 0 := by
  by_cases h : Spin.nn x y
  · obtain ⟨q, rfl⟩ := (bxS_nn_st x y).1 h
    rw [ite_eq_left h, sum_eq_single q]
    · simp
    · intro p _ hp; exact ite_eq_right fun k => hp (bxS_st_inj (add_left_cancel k)).symm
    · simp
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun q _ => ite_eq_right fun k => h ((bxS_nn_st x y).2 ⟨q, k⟩)).symm

lemma bxS_fl_sum (x y : Z4) : fl 1 x y = ∑ q, if y = x + bxS_st q then (1 : ℝ) else 0 := by
  classical
  rw [← bxS_nn_sum]; unfold fl; rw [NNReal.coe_one]

lemma bxS_fl_nn (x y : Z4) : 0 ≤ fl 1 x y := by unfold fl; split_ifs <;> simp

lemma bxS_fl_symm (x y : Z4) : fl 1 x y = fl 1 y x := by unfold fl; classical exact if_congr Spin.nn_symm rfl rfl

section tor
variable {n : ℕ} [NeZero n]

/-- The representative in the cube around the origin. -/
def bxS_c (x : Tor n) : Z4 := fun i => (x i).valMinAbs

omit [NeZero n] in
lemma bxS_pr_c (x : Tor n) : pr n (bxS_c x) = x := by ext i; exact ZMod.coe_valMinAbs _

omit [NeZero n] in
lemma bxS_c_inj : Function.Injective (bxS_c (n := n)) := fun x y h => by rw [← bxS_pr_c x, h, bxS_pr_c]

omit [NeZero n] in
lemma bxS_pr_add (x y : Z4) : pr n (x + y) = pr n x + pr n y := by ext i; simp [Flat.pr]

lemma bxS_c_le (x : Tor n) : nrm (bxS_c x) ≤ n / 2 := nrm_le.2 fun _ => ZMod.natAbs_valMinAbs_le _

lemma bxS_c_pr {v : Z4} (h : 2 * nrm v < n) : bxS_c (pr n v) = v := by
  ext i
  have := le_nrm v i
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> omega⟩

lemma bxS_c_pr_le (v : Z4) : nrm (bxS_c (pr n v)) ≤ nrm v := by
  by_cases h : 2 * nrm v < n
  · rw [bxS_c_pr h]
  · have := bxS_c_le (pr n v); omega

lemma bxS_c_add (x y : Tor n) : nrm (bxS_c (x + y)) ≤ nrm (bxS_c x) + nrm (bxS_c y) := by
  have : x + y = pr n (bxS_c x + bxS_c y) := by rw [bxS_pr_add, bxS_pr_c, bxS_pr_c]
  rw [this]
  refine (bxS_c_pr_le _).trans ?_
  have := nrm_sub_le (bxS_c x) (-bxS_c y)
  rw [sub_neg_eq_add] at this
  refine this.trans (le_of_eq ?_)
  unfold nrm; simp

lemma bxS_c_tri (x y : Tor n) : nrm (bxS_c x) ≤ nrm (bxS_c y) + nrm (bxS_c (y - x)) := by
  have e : x = y + -(y - x) := by abel
  have h := bxS_c_add y (-(y - x))
  rw [← e] at h
  refine h.trans (Nat.add_le_add_left (le_of_eq ?_) _)
  unfold nrm bxS_c
  congr 1; funext i
  exact ZMod.natAbs_valMinAbs_neg _

/-- The couplings of the torus as a sum over the eight steps. -/
lemma bxS_tK_sum (x y : Tor n) : bx_tK n x y = ∑ q, if y = x + pr n (bxS_st q) then (1 : ℝ) else 0 := by
  unfold bx_tK
  rw [Matrix.of_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  have e1 : pr n (bxS_st (i, true)) = Pi.single i 1 := by
    ext l; unfold Flat.pr bxS_st
    by_cases h : l = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have e2 : x + pr n (bxS_st (i, false)) = x - Pi.single i 1 := by
    rw [sub_eq_add_neg]; congr 1
    ext l; unfold Flat.pr bxS_st
    by_cases h : l = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [e1, e2]

lemma bxS_tK_row (x : Tor n) : ∑ y, bx_tK n x y = 8 := by
  simp only [bxS_tK_sum]
  rw [sum_comm]
  simp

lemma bxS_tK_ne {x y : Tor n} (h : bx_tK n x y ≠ 0) : ∃ q, y = x + pr n (bxS_st q) := by
  by_contra k
  push Not at k
  exact h (by rw [bxS_tK_sum]; exact sum_eq_zero fun q _ => ite_eq_right (k q))

/-- The chart at `x` on the torus. -/
theorem bxS_ch_tor {mu : ℝ} {S W : Finset Z4} {r : ℕ} (S0 : (0 : Z4) ∈ S) (hS : S ⊆ zb r) (SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W) (hr : 2 * r + 1 < n)
    {b : Tor n → ℝ} {R : ℕ} (hb : ∀ z, R ≤ nrm (bxS_c z) → mu ≤ b z) (x : Tor n) (hx : R + (r + 1) ≤ nrm (bxS_c x)) :
    ∃ A g, bxS_Ch mu S W b (bx_tK n) x A g ∧ (∀ z ∈ A, nrm (bxS_c x) ≤ nrm (bxS_c z) + (r + 1)) ∧
      ∀ z ∈ A, ∀ z', bx_tK n z z' ≠ 0 → nrm (bxS_c x) ≤ nrm (bxS_c z') + (r + 1) := by
  classical
  set A : Finset (Tor n) := univ.filter fun z => bxS_c (z - x) ∈ S with hA
  have mA : ∀ z, z ∈ A ↔ bxS_c (z - x) ∈ S := fun z => by simp [hA]
  have nA : ∀ z ∈ A, nrm (bxS_c (z - x)) ≤ r := fun z hz => mem_zb.1 (hS ((mA z).1 hz))
  have stp : ∀ z q, z + pr n (bxS_st q) - x = pr n (bxS_c (z - x) + bxS_st q) := fun z q => by rw [bxS_pr_add, bxS_pr_c]; abel
  have n1 : ∀ z ∈ A, ∀ q, nrm (bxS_c (z - x) + bxS_st q) ≤ r + 1 := fun z hz q => by
    have h1 := nrm_sub_le (bxS_c (z - x)) (-bxS_st q)
    have h2 : nrm (-bxS_st q) = nrm (bxS_st q) := by unfold nrm; simp
    rw [sub_neg_eq_add, h2] at h1
    have := nA z hz; have := bxS_st_nrm q; omega
  refine ⟨A, fun z => bxS_c (z - x), ⟨?_, ?_, fun z hz => (mA z).1 hz, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [mA, sub_self]; convert S0; ext i; simp [bxS_c]
  · rw [sub_self]; ext i; simp [bxS_c]
  · exact fun z _ z' _ h => sub_left_injective (bxS_c_inj h)
  · intro z hz z' hz'
    rw [bxS_tK_sum, bxS_fl_sum]
    refine sum_le_sum fun q _ => ?_
    by_cases k : z' = z + pr n (bxS_st q)
    · have : bxS_c (z' - x) = bxS_c (z - x) + bxS_st q :=
        (pr_inj hr (n1 z hz q) (nA z' hz') (by rw [bxS_pr_c, ← stp, ← k])).symm
      rw [ite_eq_left k, ite_eq_left this]
    · rw [ite_eq_right k]; split_ifs <;> norm_num
  · intro z hz
    refine hb z ?_
    have := bxS_c_tri x z; have := nA z hz; omega
  · intro z hz
    simp only [bxS_nn_sum, bxS_tK_sum]
    rw [sum_comm, sum_comm (s := W \ S)]
    refine sum_le_sum fun q _ => ?_
    rw [sum_ite_eq', sum_ite_eq']
    by_cases k : z + pr n (bxS_st q) ∈ A
    · rw [ite_eq_right (by simp [k])]; split_ifs <;> norm_num
    · have h1 : bxS_c (z - x) + bxS_st q ∉ S := fun h => k ((mA _).2 (by
        rw [stp, bxS_c_pr (by have := mem_zb.1 (hS h); omega)]; exact h))
      rw [ite_eq_left (by simp [k]), ite_eq_left (mem_sdiff.2 ⟨SW _ ((mA z).1 hz) _ ((bxS_nn_st _ _).2 ⟨q, rfl⟩), h1⟩)]
  · intro z hz
    have := bxS_c_tri x z; have := nA z hz; omega
  · intro z hz z' h
    obtain ⟨q, rfl⟩ := bxS_tK_ne h
    have h1 := bxS_c_tri x (z + pr n (bxS_st q))
    rw [stp] at h1
    have := bxS_c_pr_le (n := n) (bxS_c (z - x) + bxS_st q)
    have := n1 z hz q; omega
end tor

section box
variable (V : Finset Z4)
/-- The nearest-neighbour couplings in `V`. -/
noncomputable def bxS_nK : Matrix V V ℝ := Matrix.of fun x y => fl 1 x y
variable {V}
lemma bxS_nK_nn : EntryNonneg (bxS_nK V) := fun _ _ => bxS_fl_nn _ _
lemma bxS_nK_symm : (bxS_nK V).IsSymm := Matrix.IsSymm.ext fun _ _ => bxS_fl_symm _ _
lemma bxS_nK_row (x : V) : ∑ y, bxS_nK V x y ≤ 8 := by
  unfold bxS_nK
  simp only [Matrix.of_apply, bxS_fl_sum]
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ 1 fun q _ => ?_).trans (by simp)
  rw [sum_coe_sort V fun y => if y = (x : Z4) + bxS_st q then (1 : ℝ) else 0, sum_ite_eq']
  split_ifs <;> norm_num

/-- The level in the cube: the distance to the region without a mass, inside and outside. -/
def bxS_lev (R₂ : ℕ) (x : Z4) : ℕ := min (nrm x) (R₂ - nrm x)

/-- The chart at `x` in a finite set. -/
theorem bxS_ch_box {mu : ℝ} {S W : Finset Z4} {r : ℕ} (S0 : (0 : Z4) ∈ S) (hS : S ⊆ zb r) (SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W)
    {b : V → ℝ} {R R₂ : ℕ} (hb : ∀ z : V, R ≤ bxS_lev R₂ z → mu ≤ b z) (x : V) (hx : R + (r + 1) ≤ bxS_lev R₂ x) :
    ∃ A g, bxS_Ch mu S W b (bxS_nK V) x A g ∧ (∀ z ∈ A, bxS_lev R₂ x ≤ bxS_lev R₂ z + (r + 1)) ∧
      ∀ z ∈ A, ∀ z', bxS_nK V z z' ≠ 0 → bxS_lev R₂ x ≤ bxS_lev R₂ z' + (r + 1) := by
  classical
  set A : Finset V := univ.filter fun z => (z : Z4) - x ∈ S with hA
  have mA : ∀ z, z ∈ A ↔ (z : Z4) - x ∈ S := fun z => by simp [hA]
  have nA : ∀ z ∈ A, nrm ((z : Z4) - x) ≤ r := fun z hz => mem_zb.1 (hS ((mA z).1 hz))
  have lip : ∀ (y z : Z4) (d : ℕ), nrm (z - y) ≤ d → bxS_lev R₂ y ≤ bxS_lev R₂ z + d := fun y z d h => by
    have h1 := le_nrm_sub y z
    have h2 := le_nrm_sub z y
    rw [nrm_sub_comm] at h1
    unfold bxS_lev; omega
  refine ⟨A, fun z => (z : Z4) - x, ⟨?_, sub_self _, fun z hz => (mA z).1 hz, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [mA, sub_self]; exact S0
  · exact fun z _ z' _ h => Subtype.ext (sub_left_injective h)
  · intro z _ z' _
    refine le_of_eq ?_
    unfold bxS_nK
    rw [Matrix.of_apply, bxS_fl_sum, bxS_fl_sum]
    refine sum_congr rfl fun q _ => if_congr ?_ rfl rfl
    constructor
    · intro h; rw [h]; abel
    · intro h; have := congrArg (· + (x : Z4)) h; simp only [sub_add_cancel] at this; rw [this]; abel
  · intro z hz
    refine hb z ?_
    have := lip x z r (nA z hz); omega
  · intro z hz
    simp only [bxS_nn_sum, bxS_nK, Matrix.of_apply, bxS_fl_sum]
    rw [sum_comm, sum_comm (s := W \ S)]
    refine sum_le_sum fun q _ => ?_
    rw [sum_ite_eq']
    by_cases k : ∃ z' : V, (z' : Z4) = z + bxS_st q ∧ z' ∉ A
    · obtain ⟨z', h1, h2⟩ := k
      have h3 : (z : Z4) - x + bxS_st q = z' - x := by rw [h1]; abel
      rw [sum_eq_single z' (fun y _ hy => ite_eq_right fun k => hy (Subtype.ext (k.trans h1.symm))) (fun h => absurd (by simpa using h2) h), ite_eq_left h1,
        ite_eq_left (mem_sdiff.2 ⟨SW _ ((mA z).1 hz) _ ((bxS_nn_st _ _).2 ⟨q, rfl⟩), by rw [h3]; exact mt (mA z').2 h2⟩)]
    · push Not at k
      rw [sum_eq_zero fun y hy => ite_eq_right fun h => (by simpa using hy : y ∉ A) (k y h)]
      split_ifs <;> norm_num
  · intro z hz; exact lip x z _ ((nA z hz).trans (Nat.le_succ _))
  · intro z hz z' h
    have h' : ∃ q, (z' : Z4) = z + bxS_st q := by
      by_contra k
      push Not at k
      exact h (by unfold bxS_nK; rw [Matrix.of_apply, bxS_fl_sum]; exact sum_eq_zero fun q _ => ite_eq_right (k q))
    obtain ⟨q, hq⟩ := h'
    refine lip x z' _ ?_
    have h1 := le_nrm_sub ((z' : Z4) - x) (bxS_st q)
    have h2 : (z' : Z4) - x - bxS_st q = z - x := by rw [hq]; abel
    rw [h2] at h1
    have := nA z hz; have := bxS_st_nrm q; omega
end box
end Rg
