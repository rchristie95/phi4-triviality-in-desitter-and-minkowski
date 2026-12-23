import DSTriviality.TreeBound
import DSTriviality.SphereFold

/-!
# Sums of powers of the conformal factor over the lattice

`Ω(x)³ ≤ 64 ∏ θ(x_i)` with `θ(k) = (1 + a|k|)^{-3/2}`, so that all sums reduce to one dimension.

* `sum_Om`: `a⁴ ∑ Ω³ ≤ 40000` over any finite set of sites, for `a ≤ 1`.
* `tail_Om`: the sum over sites with `a |u| ≥ R` is at most `128000 / √R`.
* `sum_inv`: `∑ |v|^{-2} ≤ 625 N²` over `0 < |v| ≤ N`.
-/

open Finset

namespace DSTriviality.Current

open Spin (Om Om_pos)

section
variable {A : Type*} [DecidableEq A] {f : A → ℝ} (h : ∀ a, 0 ≤ f a)
include h

lemma sum_union_le {s t : Finset A} : ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  rw [← sum_union_inter]; linarith [sum_nonneg fun a (_ : a ∈ s ∩ t) => h a]

lemma sum_insert_le_of_nonneg {s : Finset A} {x : A} : ∑ a ∈ insert x s, f a ≤ f x + ∑ a ∈ s, f a := by
  rw [insert_eq]; exact (sum_union_le h).trans_eq (by rw [sum_singleton])

lemma sum_biUnion_le_sum_sum {B : Type*} {u : Finset B} {t : B → Finset A} : ∑ a ∈ u.biUnion t, f a ≤ ∑ j ∈ u, ∑ a ∈ t j, f a := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert b u hb ih => rw [biUnion_insert, sum_insert hb]; exact (sum_union_le h).trans (by linarith)

end

/-- `(1 + a|k|)^{-3/2}`. -/
noncomputable def th (a : ℝ) (k : ℤ) : ℝ := 1 / √(1 + a * |(k : ℝ)|) ^ 3

lemma th_pos {a : ℝ} (ha : 0 < a) (k : ℤ) : 0 < th a k := by unfold th; positivity

lemma th_step {a : ℝ} (ha : 0 < a) (k : ℕ) : a * th a ((k + 1 : ℕ) : ℤ) ≤ 2 * (1 / √(1 + a * k) - 1 / √(1 + a * (k + 1))) := by
  unfold th
  have c : |(((k + 1 : ℕ) : ℤ) : ℝ)| = k + 1 := by push_cast; exact abs_of_nonneg (by positivity)
  rw [c]
  set p := √(1 + a * k) with hp
  set q := √(1 + a * (k + 1)) with hq
  have p0 : 0 < p := Real.sqrt_pos.2 (by positivity)
  have q0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have p2 : p ^ 2 = 1 + a * k := Real.sq_sqrt (by positivity)
  have q2 : q ^ 2 = 1 + a * (k + 1) := Real.sq_sqrt (by positivity)
  have pq : p ≤ q := Real.sqrt_le_sqrt (by nlinarith)
  have e : a = (q - p) * (q + p) := by nlinarith
  have h : 2 * (1 / p - 1 / q) - a * (1 / q ^ 3) = (q - p) * (2 * q ^ 2 - (q + p) * p) / (p * q ^ 3) := by
    rw [e]; field_simp
  have : 0 ≤ (q - p) * (2 * q ^ 2 - (q + p) * p) / (p * q ^ 3) := by
    refine div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

lemma th_range {a : ℝ} (ha : 0 < a) (m n : ℕ) : a * ∑ k ∈ range n, th a ((m + k + 1 : ℕ) : ℤ) ≤ 2 * (1 / √(1 + a * m) - 1 / √(1 + a * (m + n))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have := th_step ha (m + n)
    push_cast at this ih ⊢
    rw [show (m : ℝ) + (n + 1) = m + n + 1 by ring]
    linarith

/-- One dimension, without the points `|k| ≤ m`. -/
lemma th_far {a : ℝ} (ha : 0 < a) (m : ℕ) (s : Finset ℤ) (hs : ∀ k ∈ s, m < |k|) : a * ∑ k ∈ s, th a k ≤ 4 / √(1 + a * m) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ k ∈ s, |k| ≤ m + n := ⟨∑ k ∈ s, k.natAbs, fun k hk => by
    have := single_le_sum (f := fun k : ℤ => k.natAbs) (fun _ _ => Nat.zero_le _) hk
    have h2 : |k| = (k.natAbs : ℤ) := Int.abs_eq_natAbs k
    have h3 : (k.natAbs : ℤ) ≤ ((∑ k ∈ s, k.natAbs : ℕ) : ℤ) := by exact_mod_cast this
    rw [h2]; omega⟩
  have sub : s ⊆ (range n).image (fun k => ((m + k + 1 : ℕ) : ℤ)) ∪ (range n).image (fun k => -((m + k + 1 : ℕ) : ℤ)) := fun k hk => by
    have h1 := hs k hk
    have h2 := hn k hk
    rw [mem_union, mem_image, mem_image]
    rcases abs_cases k with h | h
    · exact Or.inl ⟨(k - m - 1).toNat, mem_range.2 (by omega), by omega⟩
    · exact Or.inr ⟨(-k - m - 1).toNat, mem_range.2 (by omega), by omega⟩
  have b := th_range ha m n
  have q : 0 ≤ 1 / √(1 + a * (m + n)) := by positivity
  have i1 : ∑ k ∈ (range n).image (fun k => ((m + k + 1 : ℕ) : ℤ)), th a k = ∑ k ∈ range n, th a ((m + k + 1 : ℕ) : ℤ) :=
    sum_image fun x _ y _ h => by have : m + x + 1 = m + y + 1 := by exact_mod_cast h
                                  omega
  have i2 : ∑ k ∈ (range n).image (fun k => -((m + k + 1 : ℕ) : ℤ)), th a k = ∑ k ∈ range n, th a ((m + k + 1 : ℕ) : ℤ) := by
    rw [sum_image fun x _ y _ h => by have : m + x + 1 = m + y + 1 := by exact_mod_cast neg_injective h
                                      omega]
    refine sum_congr rfl fun k _ => ?_
    unfold th; push_cast; rw [abs_neg]
  have h : ∑ k ∈ s, th a k ≤ 2 * ∑ k ∈ range n, th a ((m + k + 1 : ℕ) : ℤ) := by
    refine (sum_le_sum_of_subset_of_nonneg sub fun k _ _ => (th_pos ha k).le).trans ((sum_union_le fun k => (th_pos ha k).le).trans_eq ?_)
    rw [i1, i2]; ring
  calc a * ∑ k ∈ s, th a k ≤ a * (2 * ∑ k ∈ range n, th a ((m + k + 1 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left h ha.le
    _ ≤ 2 * (2 * (1 / √(1 + a * m))) := by linarith
    _ = _ := by ring

lemma th_all {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (s : Finset ℤ) : a * ∑ k ∈ s, th a k ≤ 5 := by
  have h := th_far ha 0 (s.erase 0) fun k hk => by have := (mem_erase.1 hk).1; have := abs_pos.2 this; exact_mod_cast this
  have h2 : ∑ k ∈ s, th a k ≤ ∑ k ∈ s.erase 0, th a k + th a 0 := by
    by_cases k : (0 : ℤ) ∈ s
    · rw [sum_erase_add _ _ k]
    · rw [erase_eq_of_notMem k]; linarith [th_pos ha 0]
  have t0 : th a 0 = 1 := by simp [th]
  rw [t0] at h2
  simp only [Nat.cast_zero, mul_zero, add_zero, Real.sqrt_one, div_one] at h
  nlinarith

lemma Om_le {a : ℝ} (ha : 0 < a) (x : Z4) : Om a x ^ 3 ≤ 64 * ∏ i, th a (x i) := by
  set M := 1 + a ^ 2 * ∑ l, (x l : ℝ) ^ 2 with hM
  have M1 : 1 ≤ M := by have : 0 ≤ a ^ 2 * ∑ l, (x l : ℝ) ^ 2 := by positivity
                        linarith
  have each : ∀ i, √(1 + a * |(x i : ℝ)|) ^ 4 ≤ 2 * M := fun i => by
    have h : (x i : ℝ) ^ 2 ≤ ∑ l, (x l : ℝ) ^ 2 := single_le_sum (f := fun l => (x l : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have h2 : √(1 + a * |(x i : ℝ)|) ^ 4 = (1 + a * |(x i : ℝ)|) ^ 2 := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    have h3 : (a * |(x i : ℝ)|) ^ 2 = a ^ 2 * (x i : ℝ) ^ 2 := by rw [mul_pow, sq_abs]
    have h4 : a ^ 2 * (x i : ℝ) ^ 2 ≤ a ^ 2 * ∑ l, (x l : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
    rw [h2]
    nlinarith [sq_nonneg (1 - a * |(x i : ℝ)|)]
  set P := ∏ i, √(1 + a * |(x i : ℝ)|) with hP
  have P0 : 0 < P := prod_pos fun i _ => Real.sqrt_pos.2 (by positivity)
  have P4 : P ^ 4 ≤ (2 * M) ^ 4 := by
    rw [hP, ← prod_pow]
    exact (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => each i).trans_eq (by simp)
  have P1 : P ≤ 2 * M := le_of_pow_le_pow_left₀ (by norm_num) (by linarith) P4
  have e : ∏ i, th a (x i) = 1 / P ^ 3 := by
    unfold th; rw [prod_div_distrib, prod_const_one, hP, prod_pow]
  have : Om a x = 2 / M := rfl
  rw [e, this, div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := pow_le_pow_left₀ P0.le P1 3
  nlinarith

lemma Om_two (a : ℝ) (x : Z4) : Om a x ≤ 2 := by
  unfold Om
  exact div_le_self (by norm_num) (by have : 0 ≤ a ^ 2 * ∑ l, (x l : ℝ) ^ 2 := by positivity
                                      linarith)

/-- `a⁴ ∑ ∏ θ` factorises. -/
lemma sum_prod {a : ℝ} (t : Fin 4 → Finset ℤ) : a ^ 4 * ∑ x ∈ Fintype.piFinset t, ∏ i, th a (x i) = ∏ i, (a * ∑ k ∈ t i, th a k) := by
  rw [prod_mul_distrib, prod_univ_sum]; simp

theorem sum_Om {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (s : Finset Z4) : a ^ 4 * ∑ x ∈ s, Om a x ^ 3 ≤ 40000 := by
  have sub : s ⊆ Fintype.piFinset fun i => s.image fun x => x i := fun x hx => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hx
  have h : ∑ x ∈ s, Om a x ^ 3 ≤ 64 * ∑ x ∈ Fintype.piFinset fun i => s.image fun x => x i, ∏ i, th a (x i) := by
    rw [mul_sum]
    exact (sum_le_sum fun x _ => Om_le ha x).trans (sum_le_sum_of_subset_of_nonneg sub fun x _ _ => mul_nonneg (by norm_num) (prod_nonneg fun i _ => (th_pos ha _).le))
  calc _ ≤ a ^ 4 * (64 * ∑ x ∈ Fintype.piFinset fun i => s.image fun x => x i, ∏ i, th a (x i)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 64 * ∏ i, (a * ∑ k ∈ s.image fun x => x i, th a k) := by rw [← sum_prod]; ring
    _ ≤ 64 * ∏ _i : Fin 4, (5 : ℝ) := mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => mul_nonneg ha.le (sum_nonneg fun k _ => (th_pos ha k).le)) fun i _ => th_all ha h1 _) (by norm_num)
    _ = _ := by norm_num

theorem tail_Om {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) {R : ℝ} (hR : 1 ≤ R) (s : Finset Z4) (hs : ∀ x ∈ s, R ≤ a * nrm x) :
    a ^ 4 * ∑ x ∈ s, Om a x ^ 3 ≤ 128000 / √R := by
  classical
  -- one coordinate is large
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, R ≤ 1 + a * m ∧ ∀ n : ℕ, R ≤ a * n → m < n := by
    refine ⟨⌈R / a⌉₊ - 1, ?_, fun n hn => ?_⟩
    · have h : R / a ≤ ⌈R / a⌉₊ := Nat.le_ceil _
      have p : 1 ≤ ⌈R / a⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
      rw [div_le_iff₀ ha] at h
      push_cast [Nat.cast_sub p]
      nlinarith
    · have p : 1 ≤ ⌈R / a⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
      have : ⌈R / a⌉₊ ≤ n := Nat.ceil_le.2 (by rw [div_le_iff₀ ha]; linarith)
      omega
  set t : Fin 4 → Finset ℤ := fun i => s.image fun x => x i with ht
  set f : Z4 → ℝ := fun x => 64 * ∏ i, th a (x i) with hf
  have f0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (by norm_num) (prod_nonneg fun i _ => (th_pos ha _).le)
  have sub : s ⊆ univ.biUnion fun j : Fin 4 => Fintype.piFinset (Function.update t j ((t j).filter fun k => m < |k|)) := fun x hx => by
    obtain ⟨j, -, hj⟩ := exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty fun i => (x i).natAbs
    refine mem_biUnion.2 ⟨j, mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩
    have big := m2 _ (hs x hx)
    by_cases h : i = j
    · subst h
      rw [Function.update_self]
      refine mem_filter.2 ⟨mem_image_of_mem _ hx, ?_⟩
      have : nrm x = (x i).natAbs := hj
      rw [Int.abs_eq_natAbs, ← this]; exact_mod_cast big
    · rw [Function.update_of_ne h]; exact mem_image_of_mem _ hx
  have one : ∀ j : Fin 4, a ^ 4 * ∑ x ∈ Fintype.piFinset (Function.update t j ((t j).filter fun k => m < |k|)), f x ≤ 64 * (4 / √R * 125) := fun j => by
    rw [← mul_sum, mul_left_comm, sum_prod]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← mul_prod_erase univ _ (mem_univ j)]
    refine mul_le_mul ?_ ?_ (prod_nonneg fun i _ => mul_nonneg ha.le (sum_nonneg fun k _ => (th_pos ha k).le)) (by positivity)
    · rw [Function.update_self]
      refine (th_far ha m _ fun k hk => (mem_filter.1 hk).2).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt m1)
    · refine (prod_le_prod₀ (fun i _ => mul_nonneg ha.le (sum_nonneg fun k _ => (th_pos ha k).le)) fun i _ => th_all ha h1 _).trans ?_
      rw [prod_const, card_erase_of_mem (mem_univ j)]; norm_num
  have h : ∑ x ∈ s, Om a x ^ 3 ≤ ∑ j : Fin 4, ∑ x ∈ Fintype.piFinset (Function.update t j ((t j).filter fun k => m < |k|)), f x :=
    (sum_le_sum fun x _ => Om_le ha x).trans ((sum_le_sum_of_subset_of_nonneg sub fun x _ _ => f0 x).trans (sum_biUnion_le_sum_sum f0))
  calc _ ≤ a ^ 4 * ∑ j : Fin 4, ∑ x ∈ Fintype.piFinset (Function.update t j ((t j).filter fun k => m < |k|)), f x := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ ∑ _j : Fin 4, 64 * (4 / √R * 125) := by rw [mul_sum]; exact sum_le_sum fun j _ => one j
    _ = _ := by simp; ring

/-- `max(1, |v|)`. -/
def mx (v : Z4) : ℕ := max 1 (nrm v)

lemma inv_step (k : ℕ) : 1 / √((k : ℝ) + 1) ≤ 2 * (√((k : ℝ) + 1) - √k) := by
  set q := √((k : ℝ) + 1) with hq
  set p := √(k : ℝ) with hp
  have q0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have p0 : 0 ≤ p := Real.sqrt_nonneg _
  have q2 : q ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  have p2 : p ^ 2 = k := Real.sq_sqrt (by positivity)
  rw [div_le_iff₀ q0]
  nlinarith [sq_nonneg (q - p)]

lemma inv_range (n : ℕ) : ∑ k ∈ range n, 1 / √((k : ℝ) + 1) ≤ 2 * √n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; have := inv_step n; push_cast; linarith

theorem sum_inv (N : ℕ) (hN : 1 ≤ N) : ∑ v ∈ zb N, 1 / (mx v : ℝ) ^ 2 ≤ 625 * (N : ℝ) ^ 2 := by
  classical
  set g : ℤ → ℝ := fun k => 1 / √(max 1 |(k : ℝ)|) with hg
  have g0 : ∀ k, 0 ≤ g k := fun k => by simp only [hg]; positivity
  have b : ∀ v : Z4, 1 / (mx v : ℝ) ^ 2 ≤ ∏ i, g (v i) := fun v => by
    have m0 : (0 : ℝ) < mx v := by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_left 1 (nrm v)))
    have e : ∏ i, g (v i) = 1 / ∏ i, √(max 1 |((v i : ℤ) : ℝ)|) := by simp only [hg]; rw [prod_div_distrib, prod_const_one]
    rw [e]
    refine one_div_le_one_div_of_le (prod_pos fun i _ => by positivity) ?_
    refine (prod_le_prod₀ (fun _ _ => by positivity) (g := fun _ => √(mx v : ℝ)) fun i _ => Real.sqrt_le_sqrt ?_).trans_eq ?_
    · have h := le_nrm v i
      have h2 : |((v i : ℤ) : ℝ)| = ((v i).natAbs : ℝ) := by rw [Nat.cast_natAbs]; push_cast; rfl
      rw [h2]
      unfold mx; push_cast
      exact max_le_max le_rfl (by exact_mod_cast h)
    · rw [prod_const, card_univ, Fintype.card_fin, show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt m0.le]
  have one : ∑ k ∈ Icc (-(N : ℤ)) N, g k ≤ 5 * √N := by
    have sub : Icc (-(N : ℤ)) N ⊆ insert 0 ((range N).image (fun k => ((k + 1 : ℕ) : ℤ)) ∪ (range N).image fun k => -((k + 1 : ℕ) : ℤ)) := fun k hk => by
      have := mem_Icc.1 hk
      rw [mem_insert, mem_union, mem_image, mem_image]
      rcases lt_trichotomy k 0 with h | h | h
      · exact Or.inr (Or.inr ⟨(-k - 1).toNat, mem_range.2 (by omega), by omega⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨(k - 1).toNat, mem_range.2 (by omega), by omega⟩)
    have i1 : ∑ k ∈ (range N).image (fun k => ((k + 1 : ℕ) : ℤ)), g k = ∑ k ∈ range N, 1 / √((k : ℝ) + 1) := by
      rw [sum_image fun x _ y _ h => by have : x + 1 = y + 1 := by exact_mod_cast h
                                        omega]
      refine sum_congr rfl fun k _ => ?_
      simp only [hg]; push_cast
      rw [abs_of_nonneg (by positivity), max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    have i2 : ∑ k ∈ (range N).image (fun k => -((k + 1 : ℕ) : ℤ)), g k = ∑ k ∈ range N, 1 / √((k : ℝ) + 1) := by
      rw [sum_image fun x _ y _ h => by have : x + 1 = y + 1 := by exact_mod_cast neg_injective h
                                        omega]
      refine sum_congr rfl fun k _ => ?_
      simp only [hg]; push_cast
      rw [abs_neg, abs_of_nonneg (by positivity), max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    have s1 : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
    have r := inv_range N
    refine (sum_le_sum_of_subset_of_nonneg sub fun k _ _ => g0 k).trans ?_
    refine (sum_insert_le_of_nonneg g0).trans ?_
    have u : ∑ k ∈ (range N).image (fun k => ((k + 1 : ℕ) : ℤ)) ∪ (range N).image (fun k => -((k + 1 : ℕ) : ℤ)), g k
        ≤ ∑ k ∈ range N, 1 / √((k : ℝ) + 1) + ∑ k ∈ range N, 1 / √((k : ℝ) + 1) := (sum_union_le g0).trans_eq (by rw [i1, i2])
    have g00 : g 0 = 1 := by simp [hg]
    rw [g00]; linarith
  have z : zb N ⊆ Fintype.piFinset fun _ : Fin 4 => Icc (-(N : ℤ)) N := fun v hv => Fintype.mem_piFinset.2 fun i => by
    have := (le_nrm v i).trans (mem_zb.1 hv)
    exact mem_Icc.2 (by omega)
  calc _ ≤ ∑ v ∈ Fintype.piFinset fun _ : Fin 4 => Icc (-(N : ℤ)) N, ∏ i, g (v i) :=
        (sum_le_sum fun v _ => b v).trans (sum_le_sum_of_subset_of_nonneg z fun v _ _ => prod_nonneg fun i _ => g0 _)
    _ = ∏ _i : Fin 4, ∑ k ∈ Icc (-(N : ℤ)) N, g k := by rw [prod_univ_sum]
    _ ≤ ∏ _i : Fin 4, 5 * √N := prod_le_prod₀ (fun _ _ => sum_nonneg fun k _ => g0 k) fun _ _ => one
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, mul_pow, show √(N : ℝ) ^ 4 = (√(N : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]; norm_num

end DSTriviality.Current
