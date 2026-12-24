module

public import DSTriviality.HalfFold
public import DSTriviality.HomGrow

/-!
# Two halves of a box

`V` is a box with free boundary whose sides in the direction `i` are the planes `x_i = 1 - l` and `x_i = l`; `T` is the half `x_i ≥ 1`, `B` the other half.  With
`P = ⟨S_T²⟩_V` and `Y = ⟨S_T S_B⟩_V`

`dY/dJ ≥ (P - Y)² / (32 l |T|)`.

* `line`: the inequality for one line of sites in the direction `i`.
* `resp_two`, `resp_four`: the response to `S_T` grows at most by a factor away from the middle plane.
* `half_deriv`: the inequality for `dY/dJ`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Law gV near refl_refl near_refl nn_refl nn_cross G G4)
open GS (WickLaw c4)

/-! ### One line -/

/-- The current of the pair `f`, `t ↦ f (1 - t)` through the bond `(k, k+1)`. -/
noncomputable def cur (f : ℤ → ℝ) (k : ℤ) : ℝ := |f k * f (-k) - f (k + 1) * f (1 - k)|

lemma line {f : ℤ → ℝ} {l : ℕ} (f0 : ∀ t, 0 ≤ f t) (h1 : ∀ t : ℤ, 1 ≤ t → t ≤ l → f (1 - t) ≤ f t) (h2 : ∀ s t : ℤ, 1 ≤ s → s ≤ t → t ≤ l → f t ≤ 4 * f s)
    {t : ℕ} (t1 : 1 ≤ t) (tl : t ≤ l) : (f t - f (1 - t)) ^ 2 ≤ 16 * ∑ k ∈ range l, cur f k := by
  have c0 : ∀ k, 0 ≤ cur f k := fun k => abs_nonneg _
  have S0 : 0 ≤ ∑ k ∈ range l, cur f k := sum_nonneg fun _ _ => c0 _
  rcases (f0 t).eq_or_lt with e | p
  · have := h1 t (by exact_mod_cast t1) (by exact_mod_cast tl)
    have q := f0 (1 - t)
    have : f (1 - t) = 0 := by linarith
    rw [← e, this]; nlinarith
  have pm : ∀ m : ℕ, 1 ≤ m → m ≤ t → f t ≤ 4 * f m ∧ 0 < f m := fun m m1 mt => by
    have := h2 m t (by exact_mod_cast m1) (by exact_mod_cast mt) (by exact_mod_cast tl)
    exact ⟨this, by linarith⟩
  have key : ∀ m : ℕ, 1 ≤ m → m ≤ t → f t ^ 2 * (1 - f (1 - m) / f m) ≤ 16 * ∑ k ∈ range m, cur f k := by
    intro m m1
    induction m, m1 using Nat.le_induction with
    | base =>
      intro mt
      obtain ⟨a, b⟩ := pm 1 le_rfl mt
      have c := h1 1 le_rfl (by exact_mod_cast t1.trans tl)
      have z := f0 0
      simp only [range_one, sum_singleton, cur, Nat.cast_one, Nat.cast_zero, neg_zero, zero_add, sub_zero, sub_self] at a b c ⊢
      have d : f 1 * f 1 - f 0 * f 0 ≤ |f 0 * f 0 - f 1 * f 1| := by rw [abs_sub_comm]; exact le_abs_self _
      have r1 : f t ^ 2 ≤ 16 * f 1 ^ 2 := by nlinarith
      have r2 : 0 ≤ 1 - f 0 / f 1 := by rw [sub_nonneg, div_le_one b]; exact c
      have r3 : f 1 ^ 2 * (1 - f 0 / f 1) = f 1 * f 1 - f 1 * f 0 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right r1 r2, mul_le_mul_of_nonneg_left c z]
    | succ m m1 ih =>
      intro mt
      have ih := ih (by omega)
      obtain ⟨a, b⟩ := pm m m1 (by omega)
      obtain ⟨a', b'⟩ := pm (m + 1) (by omega) mt
      rw [sum_range_succ, mul_add]
      push_cast at a' b' ⊢
      have e : (1 : ℤ) - (m + 1) = -m := by ring
      rw [e]
      have d : f (m + 1) * f (1 - m) - f m * f (-m) ≤ cur f m := by unfold cur; rw [abs_sub_comm]; exact le_abs_self _
      have q : f (1 - m) / f m - f (-m) / f (m + 1) = (f (m + 1) * f (1 - m) - f m * f (-m)) / (f m * f (m + 1)) := by field_simp
      have r : f t ^ 2 ≤ 16 * (f m * f (m + 1)) := by nlinarith [mul_le_mul a a' p.le (by linarith)]
      have s : f t ^ 2 * (f (1 - m) / f m - f (-m) / f (m + 1)) ≤ 16 * cur f m := by
        rw [q, ← mul_div_assoc, div_le_iff₀ (mul_pos b b')]
        calc _ ≤ f t ^ 2 * cur f m := mul_le_mul_of_nonneg_left d (sq_nonneg _)
          _ ≤ 16 * (f m * f (m + 1)) * cur f m := mul_le_mul_of_nonneg_right r (c0 _)
          _ = _ := by ring
      linarith
  have k := key t t1 le_rfl
  have a := h1 t (by exact_mod_cast t1) (by exact_mod_cast tl)
  have b := f0 (1 - t)
  have e : f t ^ 2 * (1 - f (1 - t) / f t) = f t * (f t - f (1 - t)) := by field_simp
  rw [e] at k
  have m : ∑ k ∈ range t, cur f k ≤ ∑ k ∈ range l, cur f k := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 tl) fun _ _ _ => c0 _
  nlinarith

/-! ### The response to one half -/

/-- `V` is a product of a set in the directions other than `i` and the interval `[1 - l, l]`. -/
structure Slab (i : Fin 4) (l : ℕ) (V : Finset Z4) : Prop where
  int : ∀ x ∈ V, 1 - (l : ℤ) ≤ x i ∧ x i ≤ l
  upd : ∀ x ∈ V, ∀ t : ℤ, 1 - (l : ℤ) ≤ t → t ≤ l → Function.update x i t ∈ V

/-- The upper half. -/
def up (i : Fin 4) (V : Finset Z4) : Finset Z4 := V.filter fun x => 1 ≤ x i
/-- The lower half. -/
def lo (i : Fin 4) (V : Finset Z4) : Finset Z4 := V.filter fun x => ¬ 1 ≤ x i

/-- `⟨φ_u S_T⟩_V`. -/
noncomputable def RT (ρ : Measure ℝ) (J : ℝ≥0) (i : Fin 4) (V : Finset Z4) (u : Z4) : ℝ := ∑ y ∈ up i V, gV ρ (fl J) V u y
/-- `⟨φ_u S_B⟩_V`. -/
noncomputable def RB (ρ : Measure ℝ) (J : ℝ≥0) (i : Fin 4) (V : Finset Z4) (u : Z4) : ℝ := ∑ y ∈ lo i V, gV ρ (fl J) V u y

variable {ρ : Measure ℝ} {J : ℝ≥0} {V : Finset Z4} {i : Fin 4} {l : ℕ}

lemma RT_nonneg (hρ : Law ρ) (u : Z4) : 0 ≤ RT ρ J i V u := sum_nonneg fun _ _ => Spin.gV_nonneg hρ fl_nonneg _ _ _

lemma refl_upd (i : Fin 4) (k : ℤ) (x : Z4) : Spin.refl i k x = Function.update x i (k - x i) := rfl

lemma Slab.refl (S : Slab i l V) {x : Z4} (hx : x ∈ V) : Spin.refl i 1 x ∈ V := by
  have := S.int x hx
  exact S.upd x hx _ (by omega) (by omega)

lemma Slab.refl_iff (S : Slab i l V) (x : Z4) : Spin.refl i 1 x ∈ V ↔ x ∈ V := ⟨fun h => by rw [← refl_refl i 1 x]; exact S.refl h, S.refl⟩

/-- The symmetry of the box. -/
lemma Slab.sym (S : Slab i l V) (hρ : Law ρ) (x y : Z4) : gV ρ (fl J) V (Spin.refl i 1 x) (Spin.refl i 1 y) = gV ρ (fl J) V x y := by
  let σ : Z4 ≃ Z4 := ⟨Spin.refl i 1, Spin.refl i 1, refl_refl i 1, refl_refl i 1⟩
  have m : V.map σ.toEmbedding = V := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact S.refl hy
    · intro h; exact ⟨Spin.refl i 1 x, S.refl h, refl_refl i 1 x⟩
  have := gV_equiv (K := fl J) hρ σ (fun x y => fl_inv (nn_refl i 1) (refl_refl i 1) x y) V x y
  rwa [m] at this

lemma Slab.lo_up (S : Slab i l V) (F : Z4 → ℝ) : ∑ y ∈ lo i V, F y = ∑ y ∈ up i V, F (Spin.refl i 1 y) := by
  refine (sum_nbij' (Spin.refl i 1) (Spin.refl i 1) (fun y hy => ?_) (fun y hy => ?_) (fun y _ => refl_refl _ _ _) (fun y _ => refl_refl _ _ _) fun y _ => rfl).symm
  · obtain ⟨a, b⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨S.refl a, by rw [Spin.refl_same]; omega⟩
  · obtain ⟨a, b⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨S.refl a, by rw [Spin.refl_same]; omega⟩

lemma Slab.RB_eq (S : Slab i l V) (hρ : Law ρ) (u : Z4) : RB ρ J i V u = RT ρ J i V (Spin.refl i 1 u) := by
  unfold RB RT
  rw [S.lo_up]
  refine sum_congr rfl fun y _ => ?_
  rw [← S.sym hρ, refl_refl]

lemma RT_add (u : Z4) : ∑ y ∈ V, gV ρ (fl J) V u y = RT ρ J i V u + RB ρ J i V u := (sum_filter_add_sum_filter_not V (fun x => 1 ≤ x i) _).symm

/-- The response to `S_T` is larger in `T`. -/
lemma Slab.below (S : Slab i l V) (hρ : Law ρ) {u : Z4} (hu : u ∈ V) (u1 : 1 ≤ u i) : RT ρ J i V (Spin.refl i 1 u) ≤ RT ρ J i V u := by
  classical
  have h := box_fold (J := J) (V := V) (i := i) (k := 1) hρ odd_one (fun x _ h => (S.refl_iff x).1 h) (w := fun y => if ¬ 1 ≤ y i then 1 else 0) (fun y => by split_ifs <;> norm_num)
    (fun y n _ => by
      have : ¬ 1 ≤ y i := by unfold near at n; omega
      rw [ite_eq_left this]; split_ifs <;> norm_num) (z := Spin.refl i 1 u) (by unfold near; rw [Spin.refl_same]; omega) (by rw [refl_refl]; exact hu)
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter, refl_refl] at h
  change RB ρ J i V u ≤ RB ρ J i V _ at h
  rwa [S.RB_eq hρ, S.RB_eq hρ, refl_refl] at h

lemma Slab.resp_two (S : Slab i l V) (hρ : Law ρ) {x : Z4} (hx : x ∈ V) {s t : ℤ} (s1 : 1 ≤ s) (st : s < t) (tl : t ≤ l) (o : Odd (s + t)) :
    RT ρ J i V (Function.update x i t) ≤ 2 * RT ρ J i V (Function.update x i s) := by
  have hs : Function.update x i s ∈ V := S.upd x hx s (by omega) (by omega)
  have e : Spin.refl i (s + t) (Function.update x i s) = Function.update x i t := by
    rw [refl_upd, Function.update_self, Function.update_idem]; congr 1; ring
  have h := box_fold (J := J) (V := V) (i := i) (k := s + t) hρ o (fun y n h => by
      have a := S.int _ h
      rw [Spin.refl_same] at a
      have b : Function.update (Spin.refl i (s + t) y) i (y i) = y := by rw [refl_upd, Function.update_idem, Function.update_eq_self]
      rw [← b]
      unfold near at n
      exact S.upd _ h _ (by omega) (by omega)) (w := fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => le_rfl) (z := Function.update x i s)
      (by unfold near; rw [Function.update_self]; omega) (by rw [e]; exact S.upd x hx t (by omega) tl)
  simp only [one_mul] at h
  rw [e, RT_add (i := i), RT_add (i := i)] at h
  have b1 : 0 ≤ RB ρ J i V (Function.update x i t) := by rw [S.RB_eq hρ]; exact RT_nonneg hρ _
  have b2 : RB ρ J i V (Function.update x i s) ≤ RT ρ J i V (Function.update x i s) := by
    rw [S.RB_eq hρ]; exact S.below hρ hs (by rw [Function.update_self]; exact s1)
  linarith

lemma Slab.resp_four (S : Slab i l V) (hρ : Law ρ) {x : Z4} (hx : x ∈ V) {s t : ℤ} (s1 : 1 ≤ s) (st : s ≤ t) (tl : t ≤ l) :
    RT ρ J i V (Function.update x i t) ≤ 4 * RT ρ J i V (Function.update x i s) := by
  have p := RT_nonneg (J := J) (i := i) (V := V) hρ (Function.update x i s)
  rcases st.eq_or_lt with e | h
  · rw [← e]; linarith
  rcases Int.even_or_odd (s + t) with o | o
  · have h' : s < t - 1 := by obtain ⟨r, hr⟩ := o; omega
    have a := S.resp_two (J := J) hρ hx s1 h' (by omega) (by obtain ⟨r, hr⟩ := o; exact ⟨r - 1, by omega⟩)
    have b := S.resp_two (J := J) hρ hx (s := t - 1) (t := t) (by omega) (by omega) tl ⟨t - 1, by ring⟩
    linarith
  · have := S.resp_two (J := J) hρ hx s1 h tl o
    linarith

/-- The current through the bond from `u` to the next site in the direction `i`. -/
noncomputable def WW (ρ : Measure ℝ) (J : ℝ≥0) (i : Fin 4) (V : Finset Z4) (u : Z4) : ℝ :=
  |RT ρ J i V u * RB ρ J i V (Function.update u i (u i + 1)) - RT ρ J i V (Function.update u i (u i + 1)) * RB ρ J i V u|

/-- The sum over all lines. -/
lemma Slab.lines (S : Slab i l V) (hρ : Law ρ) : ∑ x ∈ up i V, (RT ρ J i V x - RB ρ J i V x) ^ 2 ≤ 16 * l * ∑ u ∈ V.filter fun u => 0 ≤ u i ∧ u i < (l : ℤ), WW ρ J i V u := by
  classical
  have one : ∀ x ∈ up i V, (RT ρ J i V x - RB ρ J i V x) ^ 2 ≤ 16 * ∑ k ∈ range l, WW ρ J i V (Function.update x i k) := fun x hx => by
    obtain ⟨hx, x1⟩ := mem_filter.1 hx
    have xi := S.int x hx
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x i)
    have L := line (f := fun s => RT ρ J i V (Function.update x i s)) (l := l) (fun _ => RT_nonneg hρ _) (fun s s1 sl => by
        have := S.below (J := J) hρ (S.upd x hx s (by omega) sl) (by rw [Function.update_self]; exact s1)
        rwa [refl_upd, Function.update_self, Function.update_idem] at this) (fun s t s1 st tl => S.resp_four hρ hx s1 st tl) (t := t) (by omega) (by omega)
    rw [← ht, Function.update_eq_self] at L
    rw [S.RB_eq hρ, refl_upd]
    refine L.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun k _ => ?_
    unfold cur WW
    simp only [S.RB_eq hρ, refl_upd, Function.update_self, Function.update_idem]
    rw [show (1 : ℤ) - (k + 1) = -k by ring]
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have e1 : (l : ℝ) * ∑ u ∈ V.filter fun u => 0 ≤ u i ∧ u i < (l : ℤ), WW ρ J i V u = ∑ p ∈ range l ×ˢ V.filter fun u => 0 ≤ u i ∧ u i < (l : ℤ), WW ρ J i V p.2 := by
    rw [sum_product]; simp
  rw [e1, ← sum_product' (up i V) (range l) fun x k => WW ρ J i V (Function.update x i k)]
  let F : Z4 × ℕ → ℕ × Z4 := fun p => ((p.1 i - 1).toNat, Function.update p.1 i p.2)
  have inj : Set.InjOn F (up i V ×ˢ range l : Finset (Z4 × ℕ)) := fun p hp q hq h => by
    obtain ⟨p1, p2⟩ := mem_product.1 hp
    obtain ⟨q1, q2⟩ := mem_product.1 hq
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [F] at h1 h2
    have a := (mem_filter.1 p1).2
    have b := (mem_filter.1 q1).2
    have c : p.1 i = q.1 i := by omega
    have d := congrFun h2 i
    rw [Function.update_self, Function.update_self] at d
    refine Prod.ext (funext fun j => ?_) (by exact_mod_cast d)
    by_cases e : j = i
    · rw [e]; exact c
    · have := congrFun h2 j
      rwa [Function.update_of_ne e, Function.update_of_ne e] at this
  have e : ∑ p ∈ up i V ×ˢ range l, WW ρ J i V (Function.update p.1 i p.2) = ∑ r ∈ (up i V ×ˢ range l).image F, WW ρ J i V r.2 := (sum_image (f := fun r : ℕ × Z4 => WW ρ J i V r.2) inj).symm
  rw [e]
  refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => abs_nonneg _
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
  obtain ⟨p1, p2⟩ := mem_product.1 hp
  obtain ⟨p3, p4⟩ := mem_filter.1 p1
  have p5 := S.int _ p3
  have p6 := mem_range.1 p2
  refine mem_product.2 ⟨mem_range.2 (by simp only [F]; omega), mem_filter.2 ⟨S.upd _ p3 _ (by omega) (by omega), ?_⟩⟩
  simp only [F, Function.update_self]; omega

end DSTriviality.Flat
