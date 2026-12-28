import FixedCoupling.RgNorm5
import FixedCoupling.RgMom

/-!
Tools for `notes/t3_covariance.md`, Lemma 2 (Sobolev bound with sums), on the torus `(ℤ/M)^d`.

* `mom_D l` is the product of the differences in the directions of the list `l`; `norm_diffs w` of
  `RgNorm4` is `mom_D (List.ofFn w)`.
* `mom_leib`: the discrete Leibniz rule as a bound, with the positions at which the differences are taken.
* `mom_box z a b` is the cube `z + [a, b)^d`. A block of side `R` with the corner `z` is `mom_box z 0 R`.
* `mom_sob`: the first paragraph of the proof of Lemma 2, for a block of side `R` in dimension 4:
  `R^(2|l|) |D^l f(x)|² ≤ 256 R⁻⁴ ∑_(q ≤ Q) R^(2q) ∑_(x ∈ T) |D^q f(x)|²`, `|l| + 4 ≤ Q`, `T` the block or more.

Difference from the text: `max |f| ≤ ∑_S R^|S| avg |D_S f|` is proved directly for the squares, one direction
after the other.
-/

open Finset

namespace Rg

variable {d M : ℕ}

/-- The step of a direction, on `ℤ^d`. -/
def mom_st (e : Fin d × Bool) : Fin d → ℤ := Pi.single e.1 (if e.2 then 1 else -1)

/-- The projection of `ℤ^d` to the torus. -/
def mom_pr (M : ℕ) : (Fin d → ℤ) →+ norm_Site d M where
  toFun k := fun i => (k i : ZMod M)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

lemma mom_pr_apply (k : Fin d → ℤ) (i : Fin d) : mom_pr M k i = (k i : ZMod M) := rfl

lemma mom_diff_apply (e : Fin d × Bool) (f : norm_Site d M → ℝ) (x : norm_Site d M) :
    norm_diff e f x = f (x + mom_pr M (mom_st e)) - f x := by
  have : (Pi.single e.1 (if e.2 then 1 else -1) : norm_Site d M) = mom_pr M (mom_st e) := by
    ext i
    rw [mom_pr_apply, mom_st]
    by_cases h : i = e.1
    · subst h; simp only [Pi.single_eq_same]; split_ifs <;> simp
    · simp [h]
  rw [← this]; rfl

/-- The product of the differences in the directions of a list. -/
def mom_D (l : List (Fin d × Bool)) : (norm_Site d M → ℝ) →ₗ[ℝ] (norm_Site d M → ℝ) :=
  l.foldr (fun e T => norm_diff e ∘ₗ T) LinearMap.id

lemma mom_diffs_eq {q : ℕ} (w : Fin q → Fin d × Bool) :
    (norm_diffs w : (norm_Site d M → ℝ) →ₗ[ℝ] _) = mom_D (List.ofFn w) := rfl

@[simp] lemma mom_D_nil (f : norm_Site d M → ℝ) : mom_D [] f = f := rfl

lemma mom_D_cons (e : Fin d × Bool) (l : List (Fin d × Bool)) (f : norm_Site d M → ℝ) :
    mom_D (e :: l) f = norm_diff e (mom_D l f) := rfl

lemma mom_D_append (l l' : List (Fin d × Bool)) (f : norm_Site d M → ℝ) :
    mom_D (l ++ l') f = mom_D l (mom_D l' f) := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.cons_append, mom_D_cons, ih, mom_D_cons]

lemma mom_diff_comm (e e' : Fin d × Bool) (f : norm_Site d M → ℝ) :
    norm_diff e (norm_diff e' f) = norm_diff e' (norm_diff e f) := by
  ext x
  simp only [mom_diff_apply]
  rw [add_right_comm x]; ring

lemma mom_D_diff (l : List (Fin d × Bool)) (e : Fin d × Bool) (f : norm_Site d M → ℝ) :
    mom_D l (norm_diff e f) = mom_D (e :: l) f := by
  induction l with
  | nil => rfl
  | cons e' l ih => rw [mom_D_cons, ih, mom_D_cons, mom_D_cons, mom_D_cons, mom_diff_comm]

/-- Translation. -/
def mom_tr (a : norm_Site d M) (f : norm_Site d M → ℝ) : norm_Site d M → ℝ := fun x => f (x + a)

lemma mom_D_tr (l : List (Fin d × Bool)) (a : norm_Site d M) (f : norm_Site d M → ℝ)
    (x : norm_Site d M) : mom_D l (mom_tr a f) x = mom_D l f (x + a) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => rw [mom_D_cons, mom_D_cons, mom_diff_apply, mom_diff_apply, ih, ih, add_right_comm]

/-- The sum of all steps of a list. -/
def mom_sh (l : List (Fin d × Bool)) : Fin d → ℤ := (l.map mom_st).sum

@[simp] lemma mom_sh_nil : mom_sh ([] : List (Fin d × Bool)) = 0 := rfl

lemma mom_sh_cons (e : Fin d × Bool) (l : List (Fin d × Bool)) :
    mom_sh (e :: l) = mom_st e + mom_sh l := by simp [mom_sh]

lemma mom_st_le (e : Fin d × Bool) (i : Fin d) : |mom_st e i| ≤ 1 := by
  rw [mom_st]
  by_cases h : i = e.1
  · subst h; simp only [Pi.single_eq_same]; split_ifs <;> simp
  · simp [h]

/-- The discrete Leibniz rule for products, as a bound. -/
theorem mom_leib (l : List (Fin d × Bool)) (u v : norm_Site d M → ℝ) (r K : ℝ)
    (h : ∀ l₁ l₂ : List (Fin d × Bool), l₁.length + l₂.length ≤ l.length → ∀ y,
      |mom_D l₁ u y| * |mom_D l₂ v (y + mom_pr M (mom_sh l₁))| ≤ K * r ^ (l₁.length + l₂.length))
    (x : norm_Site d M) : |mom_D l (u * v) x| ≤ 2 ^ l.length * K * r ^ l.length := by
  induction l generalizing u v K x with
  | nil =>
    have := h [] [] le_rfl x
    simpa [abs_mul] using this
  | cons e l ih =>
    have e1 : norm_diff e (u * v) =
        norm_diff e u * mom_tr (mom_pr M (mom_st e)) v + u * norm_diff e v := by
      ext y
      simp only [mom_diff_apply, Pi.mul_apply, Pi.add_apply, mom_tr]; ring
    rw [← mom_D_diff, e1, map_add, Pi.add_apply]
    have h1 := ih (norm_diff e u) (mom_tr (mom_pr M (mom_st e)) v) (K * r) (fun l₁ l₂ hl y => by
      have := h (e :: l₁) l₂ (by simp only [List.length_cons]; omega) y
      rw [mom_D_diff, mom_D_tr, add_assoc, ← map_add, add_comm (mom_sh l₁), ← mom_sh_cons]
      refine this.trans (le_of_eq ?_)
      rw [List.length_cons]; ring) x
    have h2 := ih u (norm_diff e v) (K * r) (fun l₁ l₂ hl y => by
      have := h l₁ (e :: l₂) (by simp only [List.length_cons]; omega) y
      rw [mom_D_diff]
      refine this.trans (le_of_eq ?_)
      rw [List.length_cons]; ring) x
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [List.length_cons]; ring

/-- Where a product of differences is not zero, the function is not zero nearby. -/
lemma mom_D_supp (l : List (Fin d × Bool)) (u : norm_Site d M → ℝ) (y : norm_Site d M)
    (h : mom_D l u y ≠ 0) : ∃ k : Fin d → ℤ, (∀ i, |k i| ≤ l.length) ∧
      u (y + mom_pr M (mom_sh l) - mom_pr M k) ≠ 0 := by
  induction l generalizing y with
  | nil => exact ⟨0, by simp, by simpa using h⟩
  | cons e l ih =>
    rw [mom_D_cons, mom_diff_apply] at h
    by_cases h1 : mom_D l u (y + mom_pr M (mom_st e)) = 0
    · have h2 : mom_D l u y ≠ 0 := fun h2 => h (by rw [h1, h2, sub_zero])
      obtain ⟨k, hk, hu⟩ := ih y h2
      refine ⟨k + mom_st e, fun i => ?_, ?_⟩
      · rw [Pi.add_apply, List.length_cons]
        push_cast
        exact (abs_add_le _ _).trans (add_le_add (hk i) (mom_st_le e i))
      · rw [mom_sh_cons, map_add, map_add]
        convert hu using 2; abel
    · obtain ⟨k, hk, hu⟩ := ih _ h1
      refine ⟨k, fun i => (hk i).trans (by simp), ?_⟩
      rw [mom_sh_cons, map_add]
      convert hu using 2; abel

/-! ### Cubes -/

section box
variable [NeZero M]

open Classical in
/-- The cube `z + [a, b)^d` on the torus. -/
noncomputable def mom_box (z : norm_Site d M) (a b : ℤ) : Finset (norm_Site d M) :=
  univ.filter fun x => ∃ k : Fin d → ℤ, (∀ i, a ≤ k i ∧ k i < b) ∧ x = z + mom_pr M k

lemma mom_mem_box {z x : norm_Site d M} {a b : ℤ} :
    x ∈ mom_box z a b ↔ ∃ k : Fin d → ℤ, (∀ i, a ≤ k i ∧ k i < b) ∧ x = z + mom_pr M k := by
  simp [mom_box]

lemma mom_box_mono (z : norm_Site d M) {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    mom_box z a b ⊆ mom_box z a' b' := fun x hx => by
  obtain ⟨k, hk, rfl⟩ := mom_mem_box.1 hx
  exact mom_mem_box.2 ⟨k, fun i => ⟨ha.trans (hk i).1, (hk i).2.trans_le hb⟩, rfl⟩

/-- Every point of a cube whose side is a union of blocks is in one of its blocks. -/
lemma mom_box_block {z x : norm_Site d M} {a b : ℤ} {R : ℕ} (hR : 0 < R)
    (hx : x ∈ mom_box z (a * R) (b * R)) :
    ∃ z', x ∈ mom_box z' 0 R ∧ mom_box z' 0 R ⊆ mom_box z (a * R) (b * R) := by
  obtain ⟨k, hk, rfl⟩ := mom_mem_box.1 hx
  have hR' : (0 : ℤ) < R := by exact_mod_cast hR
  refine ⟨z + mom_pr M fun i => R * (k i / R), mom_mem_box.2 ⟨fun i => k i % R, fun i =>
    ⟨Int.emod_nonneg _ hR'.ne', Int.emod_lt_of_pos _ hR'⟩, ?_⟩, fun y hy => ?_⟩
  · rw [add_assoc, ← map_add]
    congr 2; ext i; exact (Int.mul_ediv_add_emod _ _).symm
  · obtain ⟨k', hk', rfl⟩ := mom_mem_box.1 hy
    refine mom_mem_box.2 ⟨(fun i => R * (k i / R)) + k', fun i => ?_, by rw [add_assoc, ← map_add]⟩
    have h1 : a ≤ k i / R := (Int.le_ediv_iff_mul_le hR').2 (hk i).1
    have h2 : k i / R < b := (Int.ediv_lt_iff_lt_mul hR').2 (hk i).2
    have h3 := hk' i
    simp only [Pi.add_apply]
    constructor <;> nlinarith

end box

/-! ### The Sobolev bound on a block -/

/-- One direction. -/
lemma mom_sob1 (g : ℕ → ℝ) {R a : ℕ} (ha : a < R) :
    g a ^ 2 ≤ 2 / R * ∑ k ∈ range R, (g k ^ 2 + (R * (g (k + 1) - g k)) ^ 2) := by
  have hR : (0 : ℝ) < R := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  set T := ∑ k ∈ range R, |g (k + 1) - g k| with hT
  have h1 : ∀ m n, m ≤ n → n < R → |g n - g m| ≤ T := by
    intro m n hmn hn
    rw [← Finset.sum_Ico_sub g hmn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => abs_nonneg _
    rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
  have h2 : ∀ b ∈ range R, g a ^ 2 ≤ 2 * g b ^ 2 + 2 * T ^ 2 := by
    intro b hb
    have hb := Finset.mem_range.1 hb
    have h3 : |g a - g b| ≤ T := by
      rcases le_total a b with h | h
      · rw [abs_sub_comm]; exact h1 a b h hb
      · exact h1 b a h ha
    have h4 : (g a - g b) ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    nlinarith [sq_nonneg (g a - 2 * g b)]
  have h5 := Finset.sum_le_sum h2
  have h6 : T ^ 2 ≤ R * ∑ k ∈ range R, (g (k + 1) - g k) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range R) (f := fun k => |g (k + 1) - g k|)
    simpa using this
  rw [Finset.sum_const, card_range, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at h5
  have h7 : ∑ k ∈ range R, (g k ^ 2 + (R * (g (k + 1) - g k)) ^ 2) =
      ∑ k ∈ range R, g k ^ 2 + R ^ 2 * ∑ k ∈ range R, (g (k + 1) - g k) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h7, div_mul_eq_mul_div, le_div_iff₀ hR]
  nlinarith

/-- The positive unit vectors. -/
def mom_e (M : ℕ) (i : Fin d) : norm_Site d M := mom_pr M (mom_st (i, true))

/-- Sums over the directions of a list. -/
def mom_N (R : ℕ) : List (Fin d) → (norm_Site d M → ℝ) → norm_Site d M → ℝ
  | [], F => F
  | i :: l, F => fun z => ∑ k ∈ range R, mom_N R l F (z + k • mom_e M i)

/-- `∑_S |R^|S| D_S f|²`. -/
def mom_V (R : ℕ) : List (Fin d) → (norm_Site d M → ℝ) → norm_Site d M → ℝ
  | [], f => fun x => f x ^ 2
  | i :: l, f => mom_V R l f + mom_V R l ((R : ℝ) • norm_diff (i, true) f)

lemma mom_N_add (R : ℕ) (l : List (Fin d)) (F G : norm_Site d M → ℝ) :
    mom_N R l (F + G) = mom_N R l F + mom_N R l G := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    ext z
    simp only [mom_N, ih, Pi.add_apply, Finset.sum_add_distrib]

lemma mom_V_nonneg (R : ℕ) (l : List (Fin d)) (f : norm_Site d M → ℝ) (x : norm_Site d M) :
    0 ≤ mom_V R l f x := by
  induction l generalizing f with
  | nil => exact sq_nonneg _
  | cons i l ih => exact add_nonneg (ih _) (ih _)

lemma mom_sob2 (R : ℕ) (l : List (Fin d)) (f : norm_Site d M → ℝ) (a : Fin d → ℕ)
    (ha : ∀ i, a i < R) (z : norm_Site d M) :
    f (z + (l.map fun i => a i • mom_e M i).sum) ^ 2 ≤ (2 / R) ^ l.length * mom_N R l (mom_V R l f) z := by
  induction l generalizing f z with
  | nil => simp [mom_N, mom_V]
  | cons i l ih =>
    set y := (l.map fun i => a i • mom_e M i).sum
    have h1 := mom_sob1 (fun k => f (z + y + k • mom_e M i)) (ha i)
    have h2 : ∀ k : ℕ, (f (z + y + (k + 1) • mom_e M i) - f (z + y + k • mom_e M i)) =
        norm_diff (i, true) f (z + y + k • mom_e M i) := fun k => by
      rw [mom_diff_apply, add_smul, one_smul, ← add_assoc]; rfl
    simp only [h2] at h1
    have h3 : z + ((i :: l).map fun i => a i • mom_e M i).sum = z + y + a i • mom_e M i := by
      simp only [List.map_cons, List.sum_cons]; abel
    rw [h3, List.length_cons, pow_succ (2 / (R : ℝ)), mul_comm (_ ^ _) (2 / (R : ℝ)), mul_assoc]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simp only [mom_N, mom_V, mom_N_add, Pi.add_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have := ih f (z + k • mom_e M i); rwa [add_right_comm] at this
    · have := ih ((R : ℝ) • norm_diff (i, true) f) (z + k • mom_e M i); rwa [add_right_comm] at this

/-- `∑_(q ≤ Q) R^(2q) ∑_(x ∈ T) |D^q f(x)|²`, all products of `q` forward and backward differences. -/
noncomputable def mom_S (R Q : ℕ) (T : Finset (norm_Site d M)) (f : norm_Site d M → ℝ) : ℝ :=
  ∑ q ∈ range (Q + 1), ∑ w : Fin q → Fin d × Bool, (R : ℝ) ^ (2 * q) * ∑ x ∈ T, norm_diffs w f x ^ 2

lemma mom_S_nonneg (R Q : ℕ) (T : Finset (norm_Site d M)) (f : norm_Site d M → ℝ) :
    0 ≤ mom_S R Q T f := by unfold mom_S; positivity

lemma mom_S_ge {R Q : ℕ} (T : Finset (norm_Site d M)) (f : norm_Site d M → ℝ)
    (l : List (Fin d × Bool)) (hl : l.length ≤ Q) :
    (R : ℝ) ^ (2 * l.length) * ∑ x ∈ T, mom_D l f x ^ 2 ≤ mom_S R Q T f := by
  have h1 := Finset.single_le_sum (f := fun q => ∑ w : Fin q → Fin d × Bool,
    (R : ℝ) ^ (2 * q) * ∑ x ∈ T, norm_diffs w f x ^ 2) (fun q _ => by positivity)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
  refine le_trans ?_ h1
  have h2 := Finset.single_le_sum (f := fun w : Fin l.length → Fin d × Bool =>
    (R : ℝ) ^ (2 * l.length) * ∑ x ∈ T, norm_diffs w f x ^ 2) (fun q _ => by positivity)
    (Finset.mem_univ l.get)
  refine le_trans (le_of_eq ?_) h2
  simp only [mom_diffs_eq, List.ofFn_get]

lemma mom_V_le (R : ℕ) (l : List (Fin d)) (f : norm_Site d M → ℝ) (T : Finset (norm_Site d M)) {K : ℝ}
    (h : ∀ S : List (Fin d × Bool), S.length ≤ l.length →
      (R : ℝ) ^ (2 * S.length) * ∑ x ∈ T, mom_D S f x ^ 2 ≤ K) :
    ∑ x ∈ T, mom_V R l f x ≤ 2 ^ l.length * K := by
  induction l generalizing f with
  | nil => simpa [mom_V] using h [] le_rfl
  | cons i l ih =>
    simp only [mom_V, Pi.add_apply, Finset.sum_add_distrib]
    have h1 := ih f fun S hS => h S (hS.trans (by simp))
    have h2 := ih ((R : ℝ) • norm_diff (i, true) f) fun S hS => by
      have := h ((i, true) :: S) (by simpa using hS)
      refine le_trans (le_of_eq ?_) this
      simp only [map_smul, mom_D_diff, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
        List.length_cons]
      ring
    rw [List.length_cons, pow_succ]; linarith

section four
variable [NeZero M]

lemma mom_sum4 {R : ℕ} (hRM : R ≤ M) (F : norm_Site 4 M → ℝ) (hF : ∀ x, 0 ≤ F x) (z : norm_Site 4 M)
    (T : Finset (norm_Site 4 M)) (hT : mom_box z 0 R ⊆ T) :
    mom_N R [0, 1, 2, 3] F z ≤ ∑ x ∈ T, F x := by
  let v : (ℕ × ℕ × ℕ × ℕ) → Fin 4 → ℤ := fun k => ![k.1, k.2.1, k.2.2.1, k.2.2.2]
  have e1 : ∀ k : ℕ × ℕ × ℕ × ℕ, z + k.1 • mom_e M 0 + k.2.1 • mom_e M 1 + k.2.2.1 • mom_e M 2 +
      k.2.2.2 • mom_e M 3 = z + mom_pr M (v k) := by
    intro k
    ext i
    fin_cases i <;> simp [mom_e, mom_pr_apply, mom_st, v]
  have e2 : mom_N R [0, 1, 2, 3] F z =
      ∑ k ∈ range R ×ˢ range R ×ˢ range R ×ˢ range R, F (z + mom_pr M (v k)) := by
    simp only [mom_N, Finset.sum_product, ← e1]
  rw [e2]
  have hinj : Set.InjOn (fun k => z + mom_pr M (v k)) ↑(range R ×ˢ range R ×ˢ range R ×ˢ range R) := by
    rintro ⟨a, b, c, e⟩ h ⟨a', b', c', e'⟩ h' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h h'
    have h1 := add_left_cancel heq
    have key : ∀ m n : ℕ, m < R → n < R → ((m : ℤ) : ZMod M) = ((n : ℤ) : ZMod M) → m = n := by
      intro m n hm hn hmn
      have : ((m : ℕ) : ZMod M) = ((n : ℕ) : ZMod M) := by exact_mod_cast hmn
      rw [ZMod.natCast_eq_natCast_iff'] at this
      rwa [Nat.mod_eq_of_lt (hm.trans_le hRM), Nat.mod_eq_of_lt (hn.trans_le hRM)] at this
    have a0 := key a a' h.1 h'.1 (congrFun h1 0)
    have a1 := key b b' h.2.1 h'.2.1 (congrFun h1 1)
    have a2 := key c c' h.2.2.1 h'.2.2.1 (congrFun h1 2)
    have a3 := key e e' h.2.2.2 h'.2.2.2 (congrFun h1 3)
    subst a0 a1 a2 a3; rfl
  rw [← Finset.sum_image (f := F) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => hT ?_) fun x _ _ => hF x
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
  simp only [Finset.mem_product, Finset.mem_range] at hk
  refine mom_mem_box.2 ⟨v k, fun i => ?_, rfl⟩
  fin_cases i <;> simp [v, hk]

/-- **The Sobolev bound on a block** of side `R`, in dimension 4. -/
theorem mom_sob {R Q : ℕ} (hRM : R ≤ M) (f : norm_Site 4 M → ℝ) (l : List (Fin 4 × Bool))
    (hl : l.length + 4 ≤ Q) {z x : norm_Site 4 M} (hx : x ∈ mom_box z 0 R)
    {T : Finset (norm_Site 4 M)} (hT : mom_box z 0 R ⊆ T) :
    (R : ℝ) ^ (2 * l.length) * mom_D l f x ^ 2 ≤ 256 * ((R : ℝ) ^ 4)⁻¹ * mom_S R Q T f := by
  obtain ⟨k, hk, rfl⟩ := mom_mem_box.1 hx
  have h1 := mom_sob2 R [0, 1, 2, 3] ((R : ℝ) ^ l.length • mom_D l f) (fun i => (k i).toNat)
    (fun i => by have := hk i; omega) z
  have e1 : z + (([0, 1, 2, 3] : List (Fin 4)).map fun i => (k i).toNat • mom_e M i).sum =
      z + mom_pr M k := by
    congr 1
    have h3 : ∀ i, (((k i).toNat : ℕ) : ZMod M) = (k i : ZMod M) := fun i => by
      have : ((k i).toNat : ℤ) = k i := Int.toNat_of_nonneg (hk i).1
      calc (((k i).toNat : ℕ) : ZMod M) = (((k i).toNat : ℤ) : ZMod M) := by push_cast; rfl
        _ = _ := by rw [this]
    ext i
    fin_cases i <;> simp [mom_e, mom_pr_apply, mom_st, h3]
  rw [e1] at h1
  have h2 := mom_sum4 hRM (mom_V R [0, 1, 2, 3] ((R : ℝ) ^ l.length • mom_D l f))
    (mom_V_nonneg R _ _) z T hT
  have h4 := mom_V_le R [0, 1, 2, 3] ((R : ℝ) ^ l.length • mom_D l f) T (K := mom_S R Q T f)
    fun S hS => by
      have h5 := mom_S_ge (R := R) (Q := Q) T f (S ++ l)
        (by simp only [List.length_append]; simp only [List.length_cons, List.length_nil] at hS; omega)
      refine le_trans (le_of_eq ?_) h5
      simp only [map_smul, mom_D_append, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
        List.length_append]
      ring
  have h6 : (R : ℝ) ^ (2 * l.length) * mom_D l f (z + mom_pr M k) ^ 2 =
      ((R : ℝ) ^ l.length • mom_D l f) (z + mom_pr M k) ^ 2 := by
    rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [h6]
  refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity)).trans (le_of_eq ?_))
  simp only [List.length_cons, List.length_nil]
  rw [div_pow]; norm_num
  ring

end four
end Rg
