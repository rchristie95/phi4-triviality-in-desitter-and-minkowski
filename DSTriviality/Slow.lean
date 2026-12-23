import DSTriviality.SphereSums

/-!
# The response varies slowly (`lem:slow`), at a fixed number of lattice steps

A positive function `f` on `ℤ⁴` that does not increase when some `|x_i|` increases varies by a factor of more than `1 + θ` within
distance `L` only near few points: `slow_card`.
-/

open Finset

namespace DSTriviality.Current

/-- `f` falls along each axis. -/
def Fall (f : Z4 → ℝ) : Prop := ∀ x y : Z4, (∀ i, |x i| ≤ |y i|) → f y ≤ f x

open Classical in
/-- Points in the box of radius `N` near which `f` varies by more than the factor `1 + θ` within distance `L`. -/
noncomputable def Bad (f : Z4 → ℝ) (θ : ℝ) (L N : ℕ) : Finset Z4 :=
  (zb N).filter fun u => ∃ x v, nrm (x - u) ≤ L ∧ nrm (v - u) ≤ L ∧ (1 + θ) * f v < f x

/-- The constant function. -/
def cst (L : ℕ) : Z4 := fun _ => L

lemma box_card (a b : ℤ) : (Fintype.piFinset fun _ : Fin 4 => Icc a b).card = (b + 1 - a).toNat ^ 4 := by simp

lemma face_card (j : Fin 4) (a : ℕ) (b : ℕ) (s t : Finset ℤ) (hs : s.card ≤ a) (ht : t.card ≤ b) :
    (Fintype.piFinset (Function.update (fun _ => t) j s)).card ≤ a * b ^ 3 := by
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ j), Function.update_self]
  refine Nat.mul_le_mul hs ?_
  calc _ = ∏ _i ∈ univ.erase j, t.card := prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    _ = t.card ^ 3 := by rw [prod_const, card_erase_of_mem (mem_univ j)]; norm_num
    _ ≤ _ := Nat.pow_le_pow_left ht 3

/-- The telescoping sum along the diagonal. -/
lemma diag {φ : Z4 → ℝ} {L N : ℕ} {lo hi : ℝ} (h : ∀ x, nrm x ≤ N + L → lo ≤ φ x ∧ φ x ≤ hi) :
    ∑ u ∈ Fintype.piFinset fun _ : Fin 4 => Icc (L : ℤ) N, (φ (u - cst L) - φ (u + cst L)) ≤ 8 * L * ((N : ℝ) + 1) ^ 3 * (hi - lo) := by
  classical
  set Q := Fintype.piFinset fun _ : Fin 4 => Icc (L : ℤ) N with hQ
  have lh : lo ≤ hi := (h 0 (by rw [nrm_zero]; omega)).1.trans (h 0 (by rw [nrm_zero]; omega)).2
  have mQ : ∀ u, u ∈ Q ↔ ∀ i, (L : ℤ) ≤ u i ∧ u i ≤ N := fun u => by simp [hQ]
  set A := Q.image fun u => u - cst L with hA
  set B := Q.image fun u => u + cst L with hB
  have iA : ∑ x ∈ A, φ x = ∑ u ∈ Q, φ (u - cst L) := sum_image fun _ _ _ _ e => sub_left_injective e
  have iB : ∑ x ∈ B, φ x = ∑ u ∈ Q, φ (u + cst L) := sum_image fun _ _ _ _ e => add_left_injective _ e
  have cA : A.card = Q.card := card_image_of_injective _ sub_left_injective
  have cB : B.card = Q.card := card_image_of_injective _ (add_left_injective _)
  have mA : ∀ x, x ∈ A ↔ ∀ i, 0 ≤ x i ∧ x i ≤ N - L := fun x => by
    rw [hA, mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      have := (mQ u).1 hu i
      simp only [Pi.sub_apply, cst]; omega
    · intro k
      exact ⟨x + cst L, (mQ _).2 fun i => by have := k i; simp only [Pi.add_apply, cst]; omega, add_sub_cancel_right _ _⟩
  have mB : ∀ x, x ∈ B ↔ ∀ i, 2 * (L : ℤ) ≤ x i ∧ x i ≤ N + L := fun x => by
    rw [hB, mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      have := (mQ u).1 hu i
      simp only [Pi.add_apply, cst]; omega
    · intro k
      exact ⟨x - cst L, (mQ _).2 fun i => by have := k i; simp only [Pi.sub_apply, cst]; omega, sub_add_cancel _ _⟩
  have c1 : (A \ B).card = (B \ A).card := by
    have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h2; omega
  have c2 : (A \ B).card ≤ 4 * (2 * L * (N + 1) ^ 3) := by
    have sub : A \ B ⊆ univ.biUnion fun j : Fin 4 => Fintype.piFinset (Function.update (fun _ => Icc (0 : ℤ) N) j (Ico (0 : ℤ) (2 * L))) := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      have h1 := (mA x).1 h1
      rw [mB] at h2
      push Not at h2
      obtain ⟨j, hj⟩ := h2
      refine mem_biUnion.2 ⟨j, mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩
      by_cases e : i = j
      · subst e
        rw [Function.update_self]
        have := h1 i
        refine mem_Ico.2 ⟨this.1, ?_⟩
        by_contra k
        have := hj (by omega); omega
      · rw [Function.update_of_ne e]
        have := h1 i
        exact mem_Icc.2 ⟨this.1, by omega⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun j _ => face_card j (2 * L) (N + 1) _ _ ?_ ?_).trans_eq ?_))
    · simp
    · simp
    · simp
  have s1 : ∑ x ∈ A \ B, φ x ≤ (A \ B).card * hi := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => (h x (nrm_le.2 fun i => ?_)).2
    have := (mA x).1 (mem_sdiff.1 hx).1 i; omega
  have s2 : (B \ A).card * lo ≤ ∑ x ∈ B \ A, φ x := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => (h x (nrm_le.2 fun i => ?_)).1
    have := (mB x).1 (mem_sdiff.1 hx).1 i; omega
  have t1 := sum_inter_add_sum_sdiff A B φ
  have t2 := sum_inter_add_sum_sdiff B A φ
  rw [inter_comm B A] at t2
  rw [sum_sub_distrib, ← iA, ← iB]
  rw [← c1] at s2
  have c3 : ((A \ B).card : ℝ) ≤ 8 * L * ((N : ℝ) + 1) ^ 3 := by
    have : ((A \ B).card : ℝ) ≤ ((4 * (2 * L * (N + 1) ^ 3) : ℕ) : ℝ) := by exact_mod_cast c2
    refine this.trans_eq (by push_cast; ring)
  calc _ ≤ (A \ B).card * (hi - lo) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right c3 (by linarith)

/-- **`lem:slow`** at fixed `L` and `θ`. -/
theorem slow_card {f : Z4 → ℝ} (hf : Fall f) {L N : ℕ} {lo hi θ : ℝ} (hθ : 0 < θ) (hlo : 0 < lo)
    (h : ∀ x, nrm x ≤ N + L → lo ≤ f x ∧ f x ≤ hi) :
    ((Bad f θ L N).card : ℝ) ≤ 8 * L * (2 * N + 1) ^ 3 + 16 * (8 * L * ((N : ℝ) + 1) ^ 3 * Real.log (hi / lo) / Real.log (1 + θ)) := by
  classical
  have hhi : 0 < hi := hlo.trans_le ((h 0 (by rw [nrm_zero]; omega)).1.trans (h 0 (by rw [nrm_zero]; omega)).2)
  have lθ : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
  set Q := Fintype.piFinset fun _ : Fin 4 => Icc (L : ℤ) N with hQ
  have mQ : ∀ u, u ∈ Q ↔ ∀ i, (L : ℤ) ≤ u i ∧ u i ≤ N := fun u => by simp [hQ]
  set E := Q.filter fun w => (1 + θ) * f (w + cst L) < f (w - cst L) with hE
  -- in one orthant
  have nQ : ∀ w ∈ Q, nrm (w - cst L) ≤ N + L ∧ nrm (w + cst L) ≤ N + L := fun w hw => by
    constructor <;> refine nrm_le.2 fun i => ?_ <;> have := (mQ w).1 hw i <;> simp only [Pi.add_apply, Pi.sub_apply, cst] <;> omega
  have e1 : (E.card : ℝ) * Real.log (1 + θ) ≤ 8 * L * ((N : ℝ) + 1) ^ 3 * Real.log (hi / lo) := by
    have d := diag (φ := fun x => Real.log (f x)) (L := L) (N := N) (lo := Real.log lo) (hi := Real.log hi) fun x hx =>
      ⟨Real.log_le_log hlo (h x hx).1, Real.log_le_log (hlo.trans_le (h x hx).1) (h x hx).2⟩
    rw [Real.log_div hhi.ne' hlo.ne']
    refine le_trans ?_ d
    rw [← nsmul_eq_mul]
    refine le_trans (card_nsmul_le_sum E (fun u => Real.log (f (u - cst L)) - Real.log (f (u + cst L))) _ fun w hw => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w hw _ => ?_)
    · obtain ⟨h1, h2⟩ := mem_filter.1 hw
      have p := hlo.trans_le (h _ (nQ w h1).2).1
      have := Real.log_le_log (by positivity) h2.le
      rw [Real.log_mul (by positivity) p.ne'] at this
      linarith
    · have p := hlo.trans_le (h _ (nQ w hw).2).1
      refine sub_nonneg.2 (Real.log_le_log p (hf _ _ fun i => ?_))
      have := (mQ w).1 hw i
      simp only [Pi.add_apply, Pi.sub_apply, cst]
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
  -- all orthants
  have sub : Bad f θ L N ⊆ (univ.biUnion fun j : Fin 4 => Fintype.piFinset (Function.update (fun _ => Icc (-(N : ℤ)) N) j (Ioo (-(L : ℤ)) L)))
      ∪ (E ×ˢ (univ : Finset (Fin 4 → Bool))).image fun q i => if q.2 i then q.1 i else -q.1 i := fun u hu => by
    obtain ⟨h1, x, v, hx, hv, hb⟩ := mem_filter.1 hu
    have h1 : ∀ i, |u i| ≤ N := fun i => by have := (le_nrm u i).trans (mem_zb.1 h1); rw [Int.abs_eq_natAbs]; exact_mod_cast this
    rw [mem_union]
    by_cases k : ∃ j, |u j| < L
    · obtain ⟨j, hj⟩ := k
      refine Or.inl (mem_biUnion.2 ⟨j, mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩)
      by_cases e : i = j
      · subst e; rw [Function.update_self]; exact mem_Ioo.2 (abs_lt.1 hj)
      · rw [Function.update_of_ne e]; exact mem_Icc.2 (abs_le.1 (h1 i))
    · push Not at k
      refine Or.inr (mem_image.2 ⟨(fun i => |u i|, fun i => decide (0 ≤ u i)), mem_product.2 ⟨mem_filter.2 ⟨(mQ _).2 fun i => ⟨k i, h1 i⟩, ?_⟩, mem_univ _⟩, ?_⟩)
      · have a1 : f x ≤ f ((fun i => |u i|) - cst L) := hf _ _ fun i => by
          have := (le_nrm (x - u) i).trans hx
          have := k i
          simp only [Pi.sub_apply, cst] at *
          rw [abs_of_nonneg (by omega)]
          rcases abs_cases (u i) with h | h <;> rcases abs_cases (x i) with h' | h' <;> omega
        have a2 : f ((fun i => |u i|) + cst L) ≤ f v := hf _ _ fun i => by
          have := (le_nrm (v - u) i).trans hv
          have := k i
          simp only [Pi.sub_apply, Pi.add_apply, cst] at *
          rw [abs_of_nonneg (a := |u i| + L) (by omega)]
          rcases abs_cases (u i) with h | h <;> rcases abs_cases (v i) with h' | h' <;> omega
        exact (mul_le_mul_of_nonneg_left a2 (by linarith)).trans_lt (hb.trans_le a1)
      · funext i
        by_cases s : 0 ≤ u i
        · simp [s, abs_of_nonneg s]
        · simp [s, abs_of_neg (not_le.1 s)]
  have c : (Bad f θ L N).card ≤ 4 * (2 * L * (2 * N + 1) ^ 3) + 16 * E.card := by
    refine (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add (card_biUnion_le.trans ((sum_le_sum fun j _ => face_card j (2 * L) (2 * N + 1) _ _ ?_ ?_).trans_eq ?_)) (card_image_le.trans_eq ?_)))
    · simp; omega
    · simp; omega
    · simp
    · rw [card_product, mul_comm]; simp
  have c' : ((Bad f θ L N).card : ℝ) ≤ 8 * L * (2 * N + 1) ^ 3 + 16 * E.card := by
    have : ((Bad f θ L N).card : ℝ) ≤ ((4 * (2 * L * (2 * N + 1) ^ 3) + 16 * E.card : ℕ) : ℝ) := by exact_mod_cast c
    refine this.trans_eq (by push_cast; ring)
  have := (le_div_iff₀ lθ).2 e1
  linarith

end DSTriviality.Current
