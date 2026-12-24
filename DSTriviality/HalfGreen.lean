module

public import DSTriviality.FlatRiem
public import DSTriviality.WeakModel

/-!
# The free lattice model for `α = 0` and `α = 1`: the bound

For `α = 1` the free model is the simple random walk on `x₃ ≥ 1` killed at `x₃ = 0`, for `α = 0` it is the walk reflected between `x₃ = 0` and `x₃ = 1`.  `Im α c s` collects what is used of this: the
image of `y` is `(y₀, y₁, y₂, c - y₃)`, with the sign `s`.  Then `ps b (x - y) + s ps b (x - y*)` is an explicit superharmonic function and bounds the covariance: `green_bound`.
-/

@[expose] public section

open Filter Topology
open DSTriviality DSTriviality.Weak4 DSTriviality.PhiFour
open DSTriviality.Current (Z4 nrm nrm_le le_nrm)

namespace FlatTriviality

/-- The image of a point. -/
def rf (c : ℤ) (y : Site) : Site := Function.update y 3 (c - y 3)

/-- `1/(|x-y|² + b) ± 1/(|x-y*|² + b)`. -/
noncomputable def FF (c : ℤ) (s b : ℝ) (y x : Site) : ℝ := ps b (x - y) + s * ps b (x - rf c y)

/-- The two cases. -/
def Im (α : ℝ) (c : ℤ) (s : ℝ) : Prop := (α = 0 ∧ c = 1 ∧ s = 1) ∨ (α = 1 ∧ c = 0 ∧ s = -1)

lemma up_sub (x y : Site) (i : Fin 4) (e : ℤ) : up x i e - y = up (x - y) i e := by
  funext j; unfold up
  by_cases k : j = i
  · subst k; simp; ring
  · simp [Function.update_of_ne k]

lemma nbs_sub (u : Site → ℝ) (x y : Site) : nbs (fun x => u (x - y)) x = nbs u (x - y) := by unfold nbs; simp only [up_sub]

/-- The lattice Laplacian of `FF`. -/
lemma LF (c : ℤ) (s b : ℝ) (y x : Site) : 8 * FF c s b y x - nbs (FF c s b y) x = Sb b (x - y) + s * Sb b (x - rf c y) := by
  have h : nbs (FF c s b y) x = nbs (ps b) (x - y) + s * nbs (ps b) (x - rf c y) := by
    rw [← nbs_sub, ← nbs_sub]; unfold nbs FF
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]; unfold Sb FF; ring

lemma ps_pos {b : ℝ} (hb : 0 < b) (v : Site) : 0 < ps b v := inv_pos.2 (by have := sqv_nn v; linarith)

/-- Two points that differ in the last coordinate. -/
lemma sqv_diff (x y : Site) (c : ℤ) : sqv (x - rf c y) = sqv (x - y) + (((x 3 : ℝ) - (c - y 3)) ^ 2 - ((x 3 : ℝ) - y 3) ^ 2) := by
  unfold sqv rf
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Pi.sub_apply, Function.update_self, Function.update_of_ne (show (0 : Fin 4) ≠ 3 by decide), Function.update_of_ne (show (1 : Fin 4) ≠ 3 by decide), Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide)]
  push_cast; ring

lemma far {α s : ℝ} {c : ℤ} (I : Im α c s) {x y : Site} (hx : 1 ≤ x 3) (hy : 1 ≤ y 3) : ((x 3 : ℝ) - y 3) ^ 2 ≤ ((x 3 : ℝ) - (c - y 3)) ^ 2 := by
  have h1 : (1:ℝ) ≤ x 3 := by exact_mod_cast hx
  have h2 : (1:ℝ) ≤ y 3 := by exact_mod_cast hy
  rcases I with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> push_cast <;> nlinarith

lemma FF_nn {α s : ℝ} {c : ℤ} (I : Im α c s) {b : ℝ} (hb : 0 < b) {x y : Site} (hx : 1 ≤ x 3) (hy : 1 ≤ y 3) : 0 ≤ FF c s b y x ∧ FF c s b y x ≤ 2 * ps b (x - y) := by
  have f := far I hx hy
  have p := ps_pos hb (x - y)
  have q := ps_pos hb (x - rf c y)
  have m : ps b (x - rf c y) ≤ ps b (x - y) := by
    refine inv_anti₀ (by have := sqv_nn (x - y); linarith) ?_
    rw [sqv_diff]; linarith
  unfold FF
  rcases I with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> constructor <;> linarith

lemma LF_nn {α s : ℝ} {c : ℤ} (I : Im α c s) {b : ℝ} (hb : 64 ≤ b) {x y : Site} (hx : 1 ≤ x 3) (hy : 1 ≤ y 3) : 0 ≤ Sb b (x - y) + s * Sb b (x - rf c y) := by
  have pos : ∀ v, 0 ≤ Sb b v := fun v => le_trans (by have := ps_pos (by linarith : 0 < b) v; positivity) (Sb_bd hb v).1
  have m : Sb b (x - rf c y) ≤ Sb b (x - y) := by
    refine Sb_anti hb (fun i hi => ?_) ?_
    · simp [rf, Function.update_of_ne hi]
    · have := far I hx hy; simp only [rf, Pi.sub_apply, Function.update_self]; push_cast; exact this
  rcases I with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · linarith [pos (x - y), pos (x - rf c y)]
  · linarith

/-- At the source. -/
lemma LF_src {α s : ℝ} {c : ℤ} (I : Im α c s) : ∃ s0 : ℝ, 0 < s0 ∧ ∀ y : Site, 1 ≤ y 3 → s0 ≤ Sb 64 (y - y) + s * Sb 64 (y - rf c y) := by
  have pos : ∀ v, 0 < Sb 64 v := fun v => lt_of_lt_of_le (by have := ps_pos (by norm_num : (0:ℝ) < 64) v; positivity) (Sb_bd le_rfl v).1
  rcases I with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact ⟨Sb 64 0, pos 0, fun y _ => by rw [sub_self]; linarith [pos (y - rf 1 y)]⟩
  · set e : Site := Function.update 0 3 2 with he
    refine ⟨Sb 64 0 - Sb 64 e, ?_, fun y hy => ?_⟩
    · rw [Sb_eq le_rfl, Sb_eq le_rfl]
      unfold sS
      simp only [he, Fin.sum_univ_four, Function.update_self, Function.update_of_ne (show (0 : Fin 4) ≠ 3 by decide), Function.update_of_ne (show (1 : Fin 4) ≠ 3 by decide), Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide), Pi.zero_apply]
      norm_num
    · have h2 : (1:ℝ) ≤ y 3 := by exact_mod_cast hy
      have : Sb 64 (y - rf 0 y) ≤ Sb 64 e := Sb_anti le_rfl (fun i hi => by simp [rf, he, Function.update_of_ne hi]) (by
        simp only [he, rf, Pi.sub_apply, Function.update_self]; push_cast; nlinarith)
      rw [sub_self]; linarith

/-! ### The matrix of the box -/

open Classical in
/-- The sum over the neighbours outside the box and above the wall. -/
noncomputable def exo (N : ℕ) (u : Site → ℝ) (x : Site) : ℝ := nbs (fun v => if v ∉ half N ∧ 1 ≤ v 3 then u v else 0) x

lemma adj_sum {N : ℕ} (x : half N) (u : Site → ℝ) : ∑ y : half N, adj N x y * u y = nbs u x - exo N u x - if (x : Site) 3 = 1 then u (up x 3 (-1)) else 0 := by
  classical
  have up3 : ∀ i e, up x.1 i e 3 = x.1 3 + if i = 3 then e else 0 := fun i e => by
    unfold up
    by_cases k : i = 3
    · subst k; simp
    · rw [Function.update_of_ne (Ne.symm k), ite_eq_right k, add_zero]
  have ne : ∀ i j (e e' : ℤ), e ≠ 0 → up x.1 i e = up x.1 j e' → i = j ∧ e = e' := fun i j e e' he h => by
    by_cases k : i = j
    · subst k; refine ⟨rfl, ?_⟩; have := congrFun h i; simpa [up] using this
    · exfalso; have := congrFun h i; simp only [up, Function.update_self, Function.update_of_ne k] at this; omega
  have t : ∀ y : half N, adj N x y * u y = ∑ i, ((if (y : Site) = up x.1 i 1 then u y else 0) + if (y : Site) = up x.1 i (-1) then u y else 0) := fun y => by
    rw [adj_ap]
    split_ifs with h
    · obtain ⟨j, hj, hl⟩ := (nbr_iff _ _).1 h
      have eq : ∀ e : ℤ, y.1 j = x.1 j + e → (y : Site) = up x.1 j e := fun e he => by
        funext l; unfold up
        by_cases k : l = j
        · subst k; rw [Function.update_self, he]
        · rw [Function.update_of_ne k, hl l k]
      rw [one_mul, Finset.sum_eq_single j]
      · rcases hj with hj | hj
        · have e := eq (-1) (by omega)
          rw [ite_eq_left e, ite_eq_right fun k => by have := (ne j j 1 (-1) (by norm_num) (k.symm.trans e)).2; omega, zero_add]
        · have e := eq 1 (by omega)
          rw [ite_eq_left e, ite_eq_right fun k => by have := (ne j j 1 (-1) (by norm_num) (e.symm.trans k)).2; omega, add_zero]
      · intro i _ hi
        have no : ∀ e : ℤ, e ≠ 0 → (y : Site) ≠ up x.1 i e := fun e he k => by
          rcases hj with hj | hj
          · exact hi (ne i j e (-1) he (k.symm.trans (eq (-1) (by omega)))).1
          · exact hi (ne i j e 1 he (k.symm.trans (eq 1 (by omega)))).1
        rw [ite_eq_right (no 1 (by norm_num)), ite_eq_right (no (-1) (by norm_num)), add_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [zero_mul]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have no : ∀ e : ℤ, |e| = 1 → (y : Site) ≠ up x.1 i e := fun e he k => h ((nbr_iff _ _).2 ⟨i, by
        have : y.1 i = x.1 i + e := by rw [k]; simp [up]
        rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).1 he with h | h <;> omega, fun l hl => by rw [k]; simp [up, Function.update_of_ne hl]⟩)
      rw [ite_eq_right (no 1 (by norm_num)), ite_eq_right (no (-1) (by norm_num)), add_zero]
  have one : ∀ v : Site, ∑ y : half N, (if (y : Site) = v then u y else 0) = if v ∈ half N then u v else 0 := fun v => by
    rw [Finset.sum_coe_sort (half N) fun y => if y = v then u y else 0, Finset.sum_ite_eq' (half N) v u]
  simp only [t]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, one]
  have sp : ∀ v : Site, (if v ∈ half N then u v else 0) = u v - (if v ∉ half N ∧ 1 ≤ v 3 then u v else 0) - if ¬ 1 ≤ v 3 then u v else 0 := fun v => by
    by_cases a : v ∈ half N
    · have := (mem_hf.1 a).2; simp [a, this]
    · by_cases b : 1 ≤ v 3 <;> simp [a, b]
  have x3 := (mem_hf.1 x.2).2
  have bot : ∑ i, ((if ¬ 1 ≤ up x.1 i 1 3 then u (up x.1 i 1) else 0) + if ¬ 1 ≤ up x.1 i (-1) 3 then u (up x.1 i (-1)) else 0) = if x.1 3 = 1 then u (up x.1 3 (-1)) else 0 := by
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · rw [ite_eq_right (by rw [up3]; simp; omega), zero_add]
      refine if_congr ?_ rfl rfl
      rw [up3]; simp; omega
    · intro i _ hi
      rw [ite_eq_right (by rw [up3, ite_eq_right hi]; omega), ite_eq_right (by rw [up3, ite_eq_right hi]; omega), add_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← bot]
  unfold exo nbs
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [sp (up x.1 i 1), sp (up x.1 i (-1))]; ring

lemma site_im {α s : ℝ} {c : ℤ} (I : Im α c s) {x : Site} (hx : 1 ≤ x 3) : siteW α x = 8 - if α = 0 ∧ x 3 = 1 then 1 else 0 := by
  have h1 : (1:ℝ) ≤ x 3 := by exact_mod_cast hx
  unfold siteW hgt
  rcases I with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
  · by_cases k : x 3 = 1
    · simp [k]; norm_num
    · have : 1 ≤ x 3 - 1 := by omega
      simp [hx, k, this, (by omega : 0 ≤ x 3)]; norm_num
  · simp only [Real.rpow_one, hx, ite_true, one_ne_zero, false_and, ite_false, (by omega : 1 ≤ x 3 + 1)]
    have : (if 1 ≤ x 3 - 1 then ((x 3 - 1 : ℤ) : ℝ) else 0) = x 3 - 1 := by
      split_ifs with k
      · push_cast; ring
      · have : x 3 = 1 := by omega
        rw [this]; norm_num
    rw [this]; push_cast; field_simp; ring

/-- What the wall does to `FF`. -/
lemma FF_wall {α s : ℝ} {c : ℤ} (I : Im α c s) (b : ℝ) {x : Site} (y : Site) (hx : x 3 = 1) : FF c s b y (up x 3 (-1)) = if α = 0 then FF c s b y x else 0 := by
  have h0 : up x 3 (-1) = Function.update x 3 0 := by unfold up; rw [hx]; norm_num
  have sq0 : ∀ z : Site, sqv (Function.update x 3 0 - z) = sqv (x - z) + ((z 3 : ℝ) ^ 2 - (1 - z 3) ^ 2) := fun z => by
    unfold sqv
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Pi.sub_apply, Function.update_self, Function.update_of_ne (show (0 : Fin 4) ≠ 3 by decide), Function.update_of_ne (show (1 : Fin 4) ≠ 3 by decide), Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide), hx]
    push_cast; ring
  have r3 : ((rf c y 3 : ℤ) : ℝ) = c - y 3 := by simp [rf]
  have d := sqv_diff x y c
  rw [hx] at d
  unfold FF ps
  rw [h0, sq0, sq0, r3, d]
  rcases I with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_left rfl]; push_cast
    rw [add_comm, one_mul, one_mul]
    congr 2 <;> ring
  · rw [ite_eq_right one_ne_zero]; push_cast
    rw [show sqv (x - y) + ((1 - (0 - (y 3 : ℝ))) ^ 2 - (1 - (y 3 : ℝ)) ^ 2) + ((0 - (y 3 : ℝ)) ^ 2 - (1 - (0 - (y 3 : ℝ))) ^ 2) = sqv (x - y) + ((y 3 : ℝ) ^ 2 - (1 - (y 3 : ℝ)) ^ 2) by ring]
    ring

variable {α s : ℝ} {c : ℤ}

/-- The matrix applied to `FF`. -/
lemma form_FF (I : Im α c s) (b : ℝ) {N : ℕ} (y : Site) (x : half N) :
    ∑ v : half N, formK α N x v * FF c s b y v = Sb b (x - y) + s * Sb b (x - rf c y) + exo N (FF c s b y) x := by
  classical
  have x3 := (mem_hf.1 x.2).2
  have e : ∑ v : half N, formK α N x v * FF c s b y v = siteW α x * FF c s b y x - ∑ v : half N, adj N x v * FF c s b y v := by
    rw [form_eq]
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [e, adj_sum, site_im I x3, ← LF]
  by_cases k : (x : Site) 3 = 1
  · rw [ite_eq_left k, FF_wall I b y k]
    by_cases a : α = 0
    · simp only [a, k, and_self, ite_true]; ring
    · simp only [a, false_and, ite_false]; ring
  · simp only [k, and_false, ite_false]; ring

/-- The matrix applied to `1`. -/
lemma form_one (I : Im α c s) {N : ℕ} (x : half N) : exo N (fun _ => 1) x ≤ ∑ v : half N, formK α N x v := by
  classical
  have x3 := (mem_hf.1 x.2).2
  have e : ∑ v : half N, formK α N x v = siteW α x - ∑ v : half N, adj N x v * (fun _ : Site => (1:ℝ)) v := by
    rw [form_eq]
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
  have n : nbs (fun _ => 1) (x : Site) = 8 := by unfold nbs; simp; norm_num
  rw [e, adj_sum x (fun _ => 1), site_im I x3, n]
  by_cases k : (x : Site) 3 = 1 <;> by_cases a : α = 0 <;> simp [k, a] <;> linarith

lemma green_app (α : ℝ) {N : ℕ} (u : half N → ℝ) (x : half N) : ∑ v, greenC α N x v * ∑ w, formK α N v w * u w = u x := by
  have h := (free_box α N).inv
  rw [← form_eq] at h
  have := congrFun (congrArg (fun M => Matrix.mulVec M u) h) x
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at this
  simpa only [Matrix.mulVec, dotProduct] using this

lemma green_nn (α : ℝ) {N : ℕ} (x y : half N) : 0 ≤ greenC α N x y := C_nn (free_box α N) x y

lemma exo_mono {N : ℕ} {u v : Site → ℝ} (h : ∀ x, x ∉ half N → 1 ≤ x 3 → u x ≤ v x) (x : Site) : exo N u x ≤ exo N v x := by
  unfold exo nbs
  refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_ <;> dsimp only <;> split_ifs with k
  · exact h _ k.1 k.2
  · exact le_rfl
  · exact h _ k.1 k.2
  · exact le_rfl

lemma exo_nn {N : ℕ} {u : Site → ℝ} (h : ∀ x, 1 ≤ x 3 → 0 ≤ u x) (x : Site) : 0 ≤ exo N u x := by
  have := exo_mono (N := N) (u := fun _ => 0) (v := u) (fun x _ hx => h x hx) x
  refine le_trans (le_of_eq ?_) this
  unfold exo nbs; simp

/-- **`FF` bounds the covariance.** -/
lemma green_le (I : Im α c s) : ∃ k : ℝ, 0 < k ∧ ∀ N, ∀ x y : half N, greenC α N x y ≤ k * FF c s 64 y x := by
  classical
  obtain ⟨s0, h0, hs⟩ := LF_src I
  refine ⟨s0⁻¹, inv_pos.2 h0, fun N x y => ?_⟩
  have y3 := (mem_hf.1 y.2).2
  have g := green_app α (fun v : half N => FF c s 64 y v) x
  simp only [form_FF I] at g
  rw [← div_eq_inv_mul, le_div_iff₀ h0, ← g]
  have n : ∀ v : half N, 0 ≤ Sb 64 (v - y) + s * Sb 64 (v - rf c y) + exo N (FF c s 64 y) v := fun v =>
    add_nonneg (LF_nn I le_rfl (mem_hf.1 v.2).2 y3) (exo_nn (fun w hw => (FF_nn I (by norm_num) hw y3).1) _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun v : half N => greenC α N x v * (Sb 64 (v - y) + s * Sb 64 (v - rf c y) + exo N (FF c s 64 y) v)) (fun v _ => mul_nonneg (green_nn α x v) (n v)) (Finset.mem_univ y))
  refine mul_le_mul_of_nonneg_left ?_ (green_nn α x y)
  linarith [hs y y3, exo_nn (N := N) (fun w hw => (FF_nn I (by norm_num : (0:ℝ) < 64) hw y3).1) y]

lemma rs_sq (x y : Site) : rs x y ^ 2 ≤ sqv (x - y) + 64 := by
  unfold rs
  have n : (nrm (x - y) : ℝ) ^ 2 ≤ sqv (x - y) := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty fun i => ((x - y) i).natAbs
    have hi : nrm (x - y) = ((x - y) i).natAbs := hi
    rw [hi, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    exact Finset.single_le_sum (f := fun i => (((x - y) i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have := sqv_nn (x - y)
  rcases max_cases (1:ℝ) (nrm (x - y)) with h | h <;> rw [h.1] <;> nlinarith

/-- **Lemma 1 of the note for `α = 0` and `α = 1`.** -/
theorem green_bound (I : Im α c s) : GreenBound α := by
  obtain ⟨k, k0, h⟩ := green_le I
  refine ⟨k * 4, fun N x y => (h N x y).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ k0.le
  have x3 := (mem_hf.1 x.2).2
  have y3 := (mem_hf.1 y.2).2
  have h1 : (1:ℝ) ≤ x.1 3 := by exact_mod_cast x3
  have h2 : (1:ℝ) ≤ y.1 3 := by exact_mod_cast y3
  have r1 := rs_one x.1 y.1
  have R := rs_sq x.1 y.1
  have p0 : 0 < rs x.1 y.1 ^ 2 := by positivity
  have ps1 : ps 64 (x.1 - y.1) ≤ (rs x.1 y.1 ^ 2)⁻¹ := inv_anti₀ p0 R
  rw [show sizeC α x.1 y.1 = Om α x.1 y.1 from rfl]
  rcases I with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have := (FF_nn (Or.inl ⟨rfl, rfl, rfl⟩) (by norm_num : (0:ℝ) < 64) x3 y3).2
    unfold Om; rw [Real.rpow_zero, mul_one]
    have : 0 < (rs x.1 y.1 ^ 2)⁻¹ := by positivity
    linarith
  · unfold FF ps Om zz
    rw [Real.rpow_one, sqv_diff]
    set q := sqv (x.1 - y.1) + 64 with hq
    have q0 : 0 < q := by linarith
    have fr := far (Or.inr ⟨rfl, rfl, rfl⟩ : Im 1 0 (-1)) x3 y3
    push_cast at fr ⊢
    set r := rs x.1 y.1
    set u : ℝ := ((x.1 3 : ℤ) : ℝ)
    set v : ℝ := ((y.1 3 : ℤ) : ℝ)
    have w : sqv (x.1 - y.1) + ((u - (0 - v)) ^ 2 - (u - v) ^ 2) + 64 = q + 4 * u * v := by rw [hq]; ring
    rw [w]
    have d3 : (u - v) ^ 2 ≤ q := by
      have := Finset.single_le_sum (f := fun i => (((x.1 - y.1) i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 3)
      have : (u - v) ^ 2 ≤ sqv (x.1 - y.1) := by simpa [sqv] using this
      linarith
    have T : max u r * max v r ≤ q + 4 * u * v := by
      rcases max_cases u r with a | a <;> rcases max_cases v r with b | b <;> rw [a.1, b.1] <;> nlinarith
    have e : q⁻¹ + -1 * (q + 4 * u * v)⁻¹ = 4 * (u * v * (q⁻¹ * (q + 4 * u * v)⁻¹)) := by
      have : q + 4 * u * v ≠ 0 := by positivity
      field_simp; ring
    rw [e, show (r ^ 2)⁻¹ * (u * v / (max u r * max v r)) = u * v * ((r ^ 2)⁻¹ * (max u r * max v r)⁻¹) by ring]
    have m0 : 0 < max u r * max v r := mul_pos (lt_max_of_lt_left (by linarith)) (lt_max_of_lt_left (by linarith))
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ p0 R) (inv_anti₀ m0 T) (by positivity) (by positivity)) (by positivity)) (by norm_num)

end FlatTriviality
