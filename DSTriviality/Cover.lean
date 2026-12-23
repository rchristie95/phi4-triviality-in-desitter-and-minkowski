import DSTriviality.Clust

/-!
# The covering lemma

If every point `u` of a finite set `𝒯 ⊂ ℤ⁴` sees other points of `𝒯` in at least `m` of the annuli `ℓ_k ≤ |v - u| ≤ ℓ_{k+1}`, `k` even,
then `𝒯` has at least `2^m` points.  This replaces the covering lemma of Aizenman and Duminil-Copin (Lemma 4.2), which has `m / 5` in
the exponent and counts all `k`.  The proof uses the fast growth of `ℓ_k`.
-/

open Finset

namespace DSTriviality.Current

variable {A : Type*} [DecidableEq A]

/-- `v` can be reached from `u` in `𝒯` by steps of length at most `τ`. -/
def Ch (d : A → A → ℕ) (𝒯 : Finset A) (τ : ℕ) (u v : A) : Prop := Relation.ReflTransGen (fun x y => y ∈ 𝒯 ∧ x ∈ 𝒯 ∧ d x y ≤ τ) u v

lemma Ch.symm {d : A → A → ℕ} (ds : ∀ x y, d x y = d y x) {𝒯 : Finset A} {τ : ℕ} {u v : A} (h : Ch d 𝒯 τ u v) : Ch d 𝒯 τ v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.head ⟨e.2.1, e.1, by rw [ds]; exact e.2.2⟩ ih

/-- A chain with short steps over a long distance has many points. -/
lemma chain_many {d : A → A → ℕ} (d0 : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z) {𝒯 : Finset A} {τ : ℕ} (hτ : 0 < τ)
    {v w : A} (hv : v ∈ 𝒯) (h : Ch d 𝒯 τ v w) {C : Finset A} (hC : ∀ z ∈ 𝒯, Ch d 𝒯 τ v z → z ∈ C) : d v w / τ < C.card := by
  have key : ∀ i ≤ d v w / τ, ∃ z ∈ C, d v z / τ = i := by
    induction h with
    | refl =>
      intro i hi
      rw [d0, Nat.zero_div] at hi
      exact ⟨v, hC v hv Relation.ReflTransGen.refl, by rw [d0, Nat.zero_div]; omega⟩
    | @tail y z hy e ih =>
      intro i hi
      by_cases k : i ≤ d v y / τ
      · exact ih i k
      · refine ⟨z, hC z e.1 (hy.tail e), ?_⟩
        have h1 : d v z ≤ d v y + τ := (tri v y z).trans (Nat.add_le_add_left e.2.2 _)
        have h2 : d v z / τ ≤ d v y / τ + 1 := (Nat.div_le_div_right h1).trans_eq (Nat.add_div_right _ hτ)
        omega
  have sub : range (d v w / τ + 1) ⊆ C.image fun z => d v z / τ := fun i hi => by
    obtain ⟨z, hz, e⟩ := key i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    exact mem_image.2 ⟨z, hz, e⟩
  have := (card_le_card sub).trans card_image_le
  rw [card_range] at this; omega

open Classical in
/-- **The covering lemma.** -/
theorem cover {d : A → A → ℕ} (d0 : ∀ x, d x x = 0) (ds : ∀ x y, d x y = d y x) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    {ℓ : ℕ → ℕ} {T : ℕ} (l1 : 2 ≤ T → 0 < ℓ 1) (mono : ∀ j k, j ≤ k → k ≤ T → ℓ j ≤ ℓ k)
    (gr : ∀ k, 2 ≤ k → k < T → 2 ^ k * ℓ (k - 1) ≤ ℓ k)
    {𝒯 : Finset A} (hne : 𝒯.Nonempty) {m : ℝ}
    (hM : ∀ u ∈ 𝒯, m ≤ ((evs T).filter fun k => ∃ v ∈ 𝒯, ℓ k ≤ d u v ∧ d u v ≤ ℓ (k + 1)).card) : (2 : ℝ) ^ m ≤ 𝒯.card := by
  set hit : A → ℕ → Prop := fun u k => ∃ v ∈ 𝒯, ℓ k ≤ d u v ∧ d u v ≤ ℓ (k + 1) with hhit
  set h : ℕ → A → ℕ := fun s u => ((Icc 1 s).filter fun i => hit u (2 * i)).card with hh
  have hle : ∀ s u, h s u ≤ s := fun s u => (card_filter_le _ _).trans (by simp)
  have hs : ∀ s u, h (s + 1) u = h s u + if hit u (2 * (s + 1)) then 1 else 0 := fun s u => by
    simp only [hh]
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), filter_insert]
    split_ifs with k
    · rw [card_insert_of_notMem (by simp)]
    · rw [add_zero]
  have main : ∀ s, (s = 0 ∨ 2 * s < T) → ∀ u ∈ 𝒯, (1 : ℝ) ≤ ∑ v ∈ 𝒯.filter (Ch d 𝒯 (ℓ (2 * s + 1)) u), (1 / 2) ^ h s v := by
    intro s
    induction s with
    | zero =>
      intro _ u hu
      have hm : u ∈ 𝒯.filter (Ch d 𝒯 (ℓ (2 * 0 + 1)) u) := mem_filter.2 ⟨hu, Relation.ReflTransGen.refl⟩
      refine le_trans ?_ (single_le_sum (f := fun v => (1 / 2 : ℝ) ^ h 0 v) (fun _ _ => by positivity) hm)
      simp [hh]
    | succ s ih =>
      intro hT u hu
      have hT : 2 * (s + 1) < T := by omega
      have ih := ih (by omega)
      set τ := ℓ (2 * s + 1) with hτ
      set τ' := ℓ (2 * (s + 1) + 1) with hτ'
      have tt : τ ≤ τ' := mono _ _ (by omega) (by omega)
      have τ0 : 0 < τ := (l1 (by omega)).trans_le (mono _ _ (by omega) (by omega))
      have up : ∀ {x y}, Ch d 𝒯 τ x y → Ch d 𝒯 τ' x y := fun h =>
        Relation.ReflTransGen.mono (fun _ _ e => ⟨e.1, e.2.1, e.2.2.trans tt⟩) _ _ h
      set C := 𝒯.filter (Ch d 𝒯 τ' u) with hC
      by_cases hA : ∃ v ∈ C, ¬ Ch d 𝒯 τ u v
      · obtain ⟨v, hv, hnv⟩ := hA
        obtain ⟨v1, v2⟩ := mem_filter.1 hv
        have dj : Disjoint (𝒯.filter (Ch d 𝒯 τ u)) (𝒯.filter (Ch d 𝒯 τ v)) := disjoint_left.2 fun z hz hz' =>
          hnv ((mem_filter.1 hz).2.trans (Ch.symm ds (mem_filter.1 hz').2))
        have sub : 𝒯.filter (Ch d 𝒯 τ u) ∪ 𝒯.filter (Ch d 𝒯 τ v) ⊆ C := union_subset
          (fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, up (mem_filter.1 hz).2⟩)
          (fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, v2.trans (up (mem_filter.1 hz).2)⟩)
        have half : ∀ z, 1 / 2 * (1 / 2 : ℝ) ^ h s z ≤ (1 / 2) ^ h (s + 1) z := fun z => by
          rw [hs, ← pow_succ']
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by split_ifs <;> omega)
        have s1 := ih u hu
        have s2 := ih v v1
        calc (1 : ℝ) ≤ 1 / 2 * (∑ z ∈ 𝒯.filter (Ch d 𝒯 τ u), (1 / 2) ^ h s z + ∑ z ∈ 𝒯.filter (Ch d 𝒯 τ v), (1 / 2) ^ h s z) := by linarith
          _ = ∑ z ∈ 𝒯.filter (Ch d 𝒯 τ u) ∪ 𝒯.filter (Ch d 𝒯 τ v), 1 / 2 * (1 / 2) ^ h s z := by rw [← sum_union dj, mul_sum]
          _ ≤ ∑ z ∈ 𝒯.filter (Ch d 𝒯 τ u) ∪ 𝒯.filter (Ch d 𝒯 τ v), (1 / 2) ^ h (s + 1) z := sum_le_sum fun z _ => half z
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
      · push Not at hA
        by_cases hB : ∃ v ∈ C, hit v (2 * (s + 1))
        · obtain ⟨v, hv, w, hw, w1, w2⟩ := hB
          obtain ⟨v1, v2⟩ := mem_filter.1 hv
          have wC : w ∈ C := mem_filter.2 ⟨hw, v2.tail ⟨hw, v1, w2⟩⟩
          have vw : Ch d 𝒯 τ v w := (Ch.symm ds (hA v hv)).trans (hA w wC)
          have many := chain_many d0 tri τ0 v1 vw (C := C) fun z hz k => mem_filter.2 ⟨hz, v2.trans (up k)⟩
          have big : 2 ^ (s + 1) ≤ d v w / τ := by
            rw [Nat.le_div_iff_mul_le τ0]
            refine le_trans ?_ ((gr (2 * (s + 1)) (by omega) hT).trans w1)
            have : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
            rw [this]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          have cc : (2 : ℝ) ^ (s + 1) ≤ C.card := by exact_mod_cast big.trans many.le
          calc (1 : ℝ) = 2 ^ (s + 1) * (1 / 2) ^ (s + 1) := by rw [← mul_pow]; norm_num
            _ ≤ C.card * (1 / 2) ^ (s + 1) := mul_le_mul_of_nonneg_right cc (by positivity)
            _ = ∑ _v ∈ C, (1 / 2 : ℝ) ^ (s + 1) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ _ := sum_le_sum fun z _ => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hle _ _)
        · push Not at hB
          refine (ih u hu).trans ?_
          have e : 𝒯.filter (Ch d 𝒯 τ u) ⊆ C := fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, up (mem_filter.1 hz).2⟩
          refine le_trans (sum_le_sum fun z hz => ?_) (sum_le_sum_of_subset_of_nonneg e fun _ _ _ => by positivity)
          rw [hs, ite_eq_right (hB z (e hz)), add_zero]
  -- the last level
  obtain ⟨u, hu⟩ := hne
  have last := main ((T - 1) / 2) (by omega) u hu
  have im : ∀ v ∈ 𝒯, m ≤ h ((T - 1) / 2) v := fun v hv => by
    refine (hM v hv).trans ?_
    have : ((evs T).filter fun k => hit v k) ⊆ ((Icc 1 ((T - 1) / 2)).filter fun i => hit v (2 * i)).image fun i => 2 * i := fun k hk => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hk
      obtain ⟨h3, ⟨i, hi⟩, h5⟩ := mem_filter.1 h1
      have := mem_range.1 h3
      have e : k = 2 * i := by omega
      subst e
      exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h2⟩, rfl⟩
    exact_mod_cast (card_le_card this).trans card_image_le
  have b : (1 : ℝ) ≤ 𝒯.card * 2 ^ (-m) := by
    refine last.trans ?_
    calc _ ≤ ∑ v ∈ 𝒯, (1 / 2 : ℝ) ^ h ((T - 1) / 2) v := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ ∑ _v ∈ 𝒯, (2 : ℝ) ^ (-m) := sum_le_sum fun v hv => by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [im v hv])
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at b
  linarith

end DSTriviality.Current
