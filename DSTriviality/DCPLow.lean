module

public import DSTriviality.DCPCrit

/-!
# The lower bound for the critical two-point function

`low_log`: at the critical coupling `J ∑_{‖x‖ ≤ 4R} S(x) ≥ c R² / (1 + log R)`.  Duminil-Copin and Panis (arXiv:2404.05700) derive a pointwise bound from their
inequality with the gradient estimate; here the inequality is averaged over the position `n` of the planes, and the differences telescope.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Flat

open Current Hankel
open Spin (Law gInf gV)
open GS (LiebLaw)

/-! ### Averaging over the planes -/

section avg
variable {Γ : ℤ → ℝ} (nn : ∀ m, 0 ≤ Γ m) (mo : ∀ a b : ℤ, |a| ≤ |b| → Γ b ≤ Γ a)
include nn mo

/-- The differences at distance `k` from the plane telescope. -/
lemma tele (R k : ℕ) (hk : k ≤ R) : ∑ n ∈ Ico (2 * R) (4 * R), (Γ (n - k) - Γ (n + k)) ≤ 2 * k * Γ R := by
  set f : ℕ → ℝ := fun n => Γ (n - k) with hf
  have e1 : ∑ n ∈ Ico (2 * R) (4 * R), Γ (n + k) = ∑ n ∈ Ico (2 * R + 2 * k) (4 * R + 2 * k), f n := by
    rw [← sum_Ico_add']
    refine sum_congr rfl fun n _ => ?_
    simp only [hf]; congr 1; push_cast; ring
  have e2 : ∑ n ∈ Ico (2 * R) (4 * R), f n ≤ ∑ n ∈ Ico (2 * R) (4 * R + 2 * k), f n :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) fun n _ _ => nn _
  have e3 := sum_Ico_consecutive f (show 2 * R ≤ 2 * R + 2 * k by omega) (show 2 * R + 2 * k ≤ 4 * R + 2 * k by omega)
  have e4 : ∑ n ∈ Ico (2 * R) (2 * R + 2 * k), f n ≤ 2 * k * Γ R := by
    refine (sum_le_card_nsmul _ _ (Γ R) fun n hn => ?_).trans_eq ?_
    · have := (mem_Ico.1 hn).1
      refine mo _ _ ?_
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
    · rw [Nat.card_Ico, nsmul_eq_mul]; congr 1; rw [Nat.add_sub_cancel_left]; push_cast; ring
  rw [sum_sub_distrib, e1]
  linarith

/-- The average over the planes `n ∈ [2R, 4R)`. -/
lemma avg_le {R : ℕ} (hR : 1 ≤ R) : ∑ n ∈ Ico (2 * R) (4 * R), ∑ k ∈ Icc 1 (2 * n), (Γ (n - k) - Γ (n + k)) / (k : ℝ) ^ 2
    ≤ 6 * (1 + Real.log R) / R * ∑ m ∈ range (4 * R + 1), Γ m := by
  set X := ∑ m ∈ range (4 * R + 1), Γ m with hX
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have X0 : 0 ≤ X := sum_nonneg fun m _ => nn _
  have L0 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  have GX : (R : ℝ) * Γ R ≤ X := by
    have : ∑ m ∈ range R, Γ R ≤ X := (sum_le_sum fun m hm => mo _ _ (by
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; have := mem_range.1 hm; omega)).trans
        (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun m _ _ => nn m)
    simpa using this
  have sp : ∀ n ∈ Ico (2 * R) (4 * R), ∑ k ∈ Icc 1 (2 * n), (Γ (n - k) - Γ (n + k)) / (k : ℝ) ^ 2 ≤ ∑ k ∈ Icc 1 R, (Γ (n - k) - Γ (n + k)) / (k : ℝ) ^ 2 + 2 * X / R ^ 2 := fun n hn => by
    obtain ⟨n1, n2⟩ := mem_Ico.1 hn
    have u : Icc 1 (2 * n) = Icc 1 R ∪ Ioc R (2 * n) := by ext k; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    have d : Disjoint (Icc 1 R) (Ioc R (2 * n)) := disjoint_left.2 fun k h1 h2 => by have := (mem_Icc.1 h1).2; have := (mem_Ioc.1 h2).1; omega
    rw [u, sum_union d]
    refine add_le_add le_rfl ?_
    calc _ ≤ ∑ k ∈ Ioc R (2 * n), Γ (n - k) / R ^ 2 := sum_le_sum fun k hk => by
          have : (R : ℝ) ≤ k := by exact_mod_cast (mem_Ioc.1 hk).1.le
          have a := nn (n - k)
          have b := nn (n + k)
          exact div_le_div₀ a (by linarith) (by positivity) (pow_le_pow_left₀ R0.le this 2)
      _ = (∑ k ∈ Ioc R (2 * n), Γ (n - k)) / R ^ 2 := (sum_div _ _ _).symm
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          -- each value is taken at most twice
          have c : ∀ k ∈ Ioc R (2 * n), Γ (n - k) = Γ ((((n : ℤ) - k).natAbs : ℕ) : ℤ) := fun k _ =>
            le_antisymm (mo _ _ (by simp)) (mo _ _ (by simp))
          rw [sum_congr rfl c]
          have s1 : Ioc R (2 * n) ⊆ range (n + 1) ∪ Icc n (2 * n) := fun k hk => by
            have := mem_Ioc.1 hk; simp only [mem_union, mem_range, mem_Icc]; omega
          refine (sum_le_sum_of_subset_of_nonneg s1 fun k _ _ => nn _).trans ?_
          refine le_trans (b := ∑ k ∈ range (n + 1), Γ ((((n : ℤ) - k).natAbs : ℕ) : ℤ) + ∑ k ∈ Icc n (2 * n), Γ ((((n : ℤ) - k).natAbs : ℕ) : ℤ)) ?_ ?_
          · have u1 := sum_union_inter (s₁ := range (n + 1)) (s₂ := Icc n (2 * n)) (f := fun k : ℕ => Γ ((((n : ℤ) - k).natAbs : ℕ) : ℤ))
            have u2 : 0 ≤ ∑ k ∈ range (n + 1) ∩ Icc n (2 * n), Γ ((((n : ℤ) - k).natAbs : ℕ) : ℤ) := sum_nonneg fun _ _ => nn _
            linarith
          · rw [two_mul X]
            refine add_le_add ?_ ?_
            · refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => Γ m) (range_subset_range.2 (by omega : n + 1 ≤ 4 * R + 1)) fun m _ _ => nn m)
              refine sum_bij' (fun k _ => n - k) (fun k _ => n - k) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) fun k hk => ?_
              all_goals have := mem_range.1 hk
              · exact mem_range.2 (by omega)
              · exact mem_range.2 (by omega)
              · omega
              · omega
              · congr 1; omega
            · refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => Γ m) (range_subset_range.2 (by omega : n + 1 ≤ 4 * R + 1)) fun m _ _ => nn m)
              refine sum_bij' (fun k _ => k - n) (fun k _ => k + n) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) fun k hk => ?_
              · have := mem_Icc.1 hk; exact mem_range.2 (by omega)
              · have := mem_range.1 hk; exact mem_Icc.2 (by omega)
              · have := mem_Icc.1 hk; omega
              · omega
              · have := mem_Icc.1 hk; congr 1; omega
  refine (sum_le_sum sp).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ico, sum_comm]
  have near : ∑ k ∈ Icc 1 R, ∑ n ∈ Ico (2 * R) (4 * R), (Γ (n - k) - Γ (n + k)) / (k : ℝ) ^ 2 ≤ 2 * (1 + Real.log R) * (X / R) := by
    calc _ ≤ ∑ k ∈ Icc 1 R, 2 * (X / R) * (k : ℝ)⁻¹ := sum_le_sum fun k hk => by
          obtain ⟨k1, k2⟩ := mem_Icc.1 hk
          have k0 : (0 : ℝ) < k := by exact_mod_cast k1
          rw [← sum_div, div_le_iff₀ (by positivity)]
          refine (tele nn mo R k k2).trans ?_
          have : Γ R ≤ X / R := by rw [le_div_iff₀ R0]; linarith
          calc _ ≤ 2 * k * (X / R) := by gcongr
            _ = _ := by field_simp
      _ = 2 * (X / R) * ∑ k ∈ Icc 1 R, (k : ℝ)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ 2 * (X / R) * (1 + Real.log R) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := harmonic_le_one_add_log R
          rw [harmonic_eq_sum_Icc] at this
          push_cast at this; exact this
      _ = _ := by ring
  have e : (4 * R - 2 * R) • (2 * X / (R : ℝ) ^ 2) = 4 * (X / R) := by
    rw [nsmul_eq_mul, show 4 * R - 2 * R = 2 * R by omega]; push_cast; field_simp; ring
  rw [e]
  have XR : 0 ≤ X / R := by positivity
  calc _ ≤ 2 * (1 + Real.log R) * (X / R) + 4 * (1 + Real.log R) * (X / R) := by nlinarith [mul_nonneg L0 XR]
    _ = _ := by ring

end avg

/-! ### The sum over a box as a sum over layers -/

section layers
variable {G : Z4 → ℝ} (nn : ∀ x, 0 ≤ G x) (mo : ∀ x y : Z4, (∀ i, |x i| ≤ |y i|) → G y ≤ G x)

/-- The sum over the layer `x_i = m`, in a box of side `M`. -/
noncomputable def lay (G : Z4 → ℝ) (M : ℕ) (i : Fin 4) (m : ℤ) : ℝ := ∑ z ∈ zb M with z i = 0, G (Function.update z i m)

include nn mo

lemma lay_nn (M : ℕ) (i : Fin 4) (m : ℤ) : 0 ≤ lay G M i m := sum_nonneg fun _ _ => nn _

lemma lay_mo (M : ℕ) (i : Fin 4) (a b : ℤ) (h : |a| ≤ |b|) : lay G M i b ≤ lay G M i a := sum_le_sum fun z _ => mo _ _ fun j => by
  by_cases e : j = i
  · subst e; simpa using h
  · simp [e]

lemma lay_sum (M : ℕ) (i : Fin 4) : ∑ m ∈ range (M + 1), lay G M i m ≤ chiB G M := by
  unfold lay chiB
  rw [← sum_product']
  set f : ℕ × Z4 → Z4 := fun p => Function.update p.2 i (p.1 : ℤ) with hf
  have inj : Set.InjOn f (range (M + 1) ×ˢ (zb M).filter fun z => z i = 0 : Finset (ℕ × Z4)) := fun p hp q hq h => by
    have p1 := (mem_filter.1 (mem_product.1 (mem_coe.1 hp)).2).2
    have q1 := (mem_filter.1 (mem_product.1 (mem_coe.1 hq)).2).2
    have h1 : p.1 = q.1 := by have := congrFun h i; simp only [hf, Function.update_self] at this; exact_mod_cast this
    refine Prod.ext h1 (funext fun j => ?_)
    by_cases e : j = i
    · subst e; rw [p1, q1]
    · have := congrFun h j; simpa [hf, e] using this
  calc _ = ∑ x ∈ (range (M + 1) ×ˢ (zb M).filter fun z => z i = 0).image f, G x := (sum_image (f := G) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        obtain ⟨p1, p2⟩ := mem_product.1 hp
        have p3 := mem_zb.1 (mem_filter.1 p2).1
        refine mem_zb.2 (nrm_le.2 fun j => ?_)
        by_cases e : j = i
        · subst e; have := mem_range.1 p1; simp [hf]; omega
        · simp only [hf, Function.update_of_ne e]; exact nrm_le.1 p3 j) fun _ _ _ => nn _

/-- The sum of the differences for one plane. -/
lemma plane_le {n M : ℕ} (hnM : n ≤ M) (q : Fin 4 × Bool) : ∑ x ∈ zb n with 0 < ht n q x, (G x - G (rth n q x)) / (ht n q x : ℝ) ^ 2
    ≤ ∑ k ∈ Icc 1 (2 * n), (lay G M q.1 (n - k) - lay G M q.1 (n + k)) / (k : ℝ) ^ 2 := by
  have e : ∑ k ∈ Icc 1 (2 * n), (lay G M q.1 (n - k) - lay G M q.1 (n + k)) / (k : ℝ) ^ 2
      = ∑ p ∈ Icc 1 (2 * n) ×ˢ (zb M).filter fun z => z q.1 = 0, (G (Function.update p.2 q.1 ((n : ℤ) - (p.1 : ℤ))) - G (Function.update p.2 q.1 ((n : ℤ) + (p.1 : ℤ)))) / (p.1 : ℝ) ^ 2 := by
    rw [sum_product]
    exact sum_congr rfl fun k _ => by unfold lay; rw [← sum_sub_distrib, sum_div]
  rw [e]
  set F : ℕ × Z4 → ℝ := fun p => (G (Function.update p.2 q.1 ((n : ℤ) - (p.1 : ℤ))) - G (Function.update p.2 q.1 ((n : ℤ) + (p.1 : ℤ)))) / (p.1 : ℝ) ^ 2 with hF
  set f : Z4 → ℕ × Z4 := fun x => ((ht n q x).toNat, Function.update x q.1 0) with hf
  have ab : ∀ a : Z4, ∀ b : Z4, (∀ i, |a i| = |b i|) → G a = G b := fun a b h => le_antisymm (mo _ _ fun i => (h i).ge) (mo _ _ fun i => (h i).le)
  have inj : Set.InjOn f ((zb n).filter fun x => 0 < ht n q x : Finset Z4) := fun x hx y hy h => by
    have x1 := (mem_filter.1 (mem_coe.1 hx)).2
    have y1 := (mem_filter.1 (mem_coe.1 hy)).2
    have h1 := (Prod.ext_iff.1 h).1
    have h2 := (Prod.ext_iff.1 h).2
    simp only [hf] at h1 h2
    funext j
    by_cases e : j = q.1
    · subst e
      have : ht n q x = ht n q y := by omega
      unfold ht at this
      rcases sgq_sq q with r | r <;> rw [r] at this <;> omega
    · have := congrFun h2 j; simpa [e] using this
  calc _ = ∑ x ∈ zb n with 0 < ht n q x, F (f x) := sum_congr rfl fun x hx => by
        have x1 := (mem_filter.1 hx).2
        have t : ((ht n q x).toNat : ℤ) = ht n q x := Int.toNat_of_nonneg x1.le
        have t' : (((ht n q x).toNat : ℕ) : ℝ) = (ht n q x : ℝ) := by exact_mod_cast t
        simp only [hF, hf, t, t', Function.update_idem]
        congr 2
        · refine ab _ _ fun j => ?_
          by_cases e : j = q.1
          · subst e; rw [Function.update_self]; unfold ht
            rcases sgq_sq q with r | r <;> rw [r]
            · congr 1; ring
            · rw [← abs_neg]; congr 1; ring
          · rw [Function.update_of_ne e]
        · refine ab _ _ fun j => ?_
          by_cases e : j = q.1
          · subst e; rw [Function.update_self]; unfold ht rth; rw [Spin.refl_same]
            rcases sgq_sq q with r | r <;> rw [r]
            · congr 1; ring
            · rw [← abs_neg]; congr 1; ring
          · rw [Function.update_of_ne e]; unfold rth; rw [Spin.refl_other e]
    _ = ∑ p ∈ ((zb n).filter fun x => 0 < ht n q x).image f, F p := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
        obtain ⟨x1, x2⟩ := mem_filter.1 hx
        have x3 := nrm_le.1 (mem_zb.1 x1)
        have x4 := x3 q.1
        refine mem_product.2 ⟨mem_Icc.2 ?_, mem_filter.2 ⟨mem_zb.2 (nrm_le.2 fun j => ?_), by simp [hf]⟩⟩
        · simp only [hf]; unfold ht at x2 ⊢
          rcases sgq_sq q with r | r <;> rw [r] at x2 ⊢ <;> omega
        · by_cases e : j = q.1
          · subst e; simp [hf]
          · simp only [hf, Function.update_of_ne e]; exact (x3 j).trans hnM) fun p _ _ => by
        refine div_nonneg (sub_nonneg.2 (mo _ _ fun j => ?_)) (by positivity)
        by_cases e : j = q.1
        · subst e; rw [Function.update_self, Function.update_self, ← sq_le_sq]
          nlinarith [(Nat.cast_nonneg n : (0 : ℤ) ≤ n), (Nat.cast_nonneg p.1 : (0 : ℤ) ≤ p.1), mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (Nat.cast_nonneg p.1 : (0 : ℤ) ≤ p.1)]
        · rw [Function.update_of_ne e, Function.update_of_ne e]

end layers

variable {ρ : Measure ℝ}

/-- **The lower bound at the critical coupling**, with constants that depend on `C` only. -/
theorem low_log' (hρ : Law ρ) (hL : LiebLaw ρ) (hD : DCPLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) {C : ℝ} (C0 : 0 ≤ C)
    (C1 : ∀ v, v ≠ 0 → Jc ρ * (SS ρ (Jc ρ) v).toReal ≤ C / (nrm v : ℝ) ^ 2)
    {N : ℕ} (hN : 32 * (4 + 64 * C) < N) {R : ℕ} (hR : N + 1 ≤ R) :
    1 / (768 * (4 + 64 * C)) * (R : ℝ) ^ 2 / (1 + Real.log R) ≤ Jc ρ * chiB (fun x => (SS ρ (Jc ρ) x).toReal) (4 * R) := by
  set A := 4 + 64 * C with hA
  have A0 : 0 < A := by positivity
  set G : Z4 → ℝ := fun x => (SS ρ (Jc ρ) x).toReal with hG
  have nn : ∀ x, 0 ≤ G x := fun x => ENNReal.toReal_nonneg
  have mo : ∀ x y : Z4, (∀ i, |x i| ≤ |y i|) → G y ≤ G x := fun x y h => ENNReal.toReal_mono (fin _ _) (S_mono hρ x y h)
  have R1 : 1 ≤ R := by omega
  have R0 : (0 : ℝ) < R := by exact_mod_cast R1
  have RN : 32 * A ≤ R := hN.le.trans (by exact_mod_cast (by omega : N ≤ R))
  have L0 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  set X := chiB G (4 * R) with hX
  have one : ∀ n ∈ Ico (2 * R) (4 * R), (1 / 4 : ℝ) ≤ 8 * A * ∑ q : Fin 4 × Bool, Jc ρ * ∑ k ∈ Icc 1 (2 * n), (lay G (4 * R) q.1 (n - k) - lay G (4 * R) q.1 (n + k)) / (k : ℝ) ^ 2 := fun n hn => by
    obtain ⟨n1, n2⟩ := mem_Ico.1 hn
    have n3 : (R : ℝ) ≤ n := by exact_mod_cast (by omega : R ≤ n)
    have R1' : (1 : ℝ) ≤ R := by exact_mod_cast R1
    have h := dcp_inf hρ hL hD fin bd C0 C1 (n := n) (by omega) (by rw [Int.cast_natCast]; nlinarith)
    refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)) (by positivity))
    rw [Int.toNat_natCast]
    exact plane_le nn mo n2.le q
  have s := sum_le_sum one
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum, sum_comm] at s
  simp only [← mul_sum] at s
  have b : ∑ q : Fin 4 × Bool, ∑ n ∈ Ico (2 * R) (4 * R), ∑ k ∈ Icc 1 (2 * n), (lay G (4 * R) q.1 (n - k) - lay G (4 * R) q.1 (n + k)) / (k : ℝ) ^ 2 ≤ 8 * (6 * (1 + Real.log R) / R * X) := by
    refine (sum_le_card_nsmul _ _ (6 * (1 + Real.log R) / R * X) fun q _ => ?_).trans_eq (by simp)
    refine (avg_le (lay_nn nn mo (4 * R) q.1) (lay_mo nn mo (4 * R) q.1) R1).trans ?_
    exact mul_le_mul_of_nonneg_left (lay_sum nn mo (4 * R) q.1) (by positivity)
  have b' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (NNReal.coe_nonneg (Jc ρ))) (by positivity : 0 ≤ 8 * A)
  have e : ((4 * R - 2 * R : ℕ) : ℝ) = 2 * R := by rw [show 4 * R - 2 * R = 2 * R by omega]; push_cast; ring
  rw [e] at s
  have f := s.trans b'
  rw [div_le_iff₀ (by positivity)]
  have g : 8 * A * (Jc ρ * (8 * (6 * (1 + Real.log R) / R * X))) = 384 * A * (1 + Real.log R) * (Jc ρ * X) / R := by ring
  rw [g, le_div_iff₀ R0] at f
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- **The lower bound at the critical coupling**: `J ∑_{‖x‖ ≤ 4R} S(x) ≥ c R² / (1 + log R)`. -/
theorem low_log (hρ : Law ρ) (hL : LiebLaw ρ) (hD : DCPLaw ρ) (fin : ∀ J x, SS ρ J x ≠ ∞) (bd : BddAbove (Sub ρ)) {C : ℝ} (C0 : 0 ≤ C)
    (C1 : ∀ v, v ≠ 0 → Jc ρ * (SS ρ (Jc ρ) v).toReal ≤ C / (nrm v : ℝ) ^ 2) :
    ∃ c > 0, ∀ᶠ R : ℕ in atTop, c * (R : ℝ) ^ 2 / (1 + Real.log R) ≤ Jc ρ * chiB (fun x => (SS ρ (Jc ρ) x).toReal) (4 * R) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (32 * (4 + 64 * C))
  exact ⟨1 / (768 * (4 + 64 * C)), by positivity, (eventually_ge_atTop (N + 1)).mono fun R hR => low_log' hρ hL hD fin bd C0 C1 hN hR⟩

end DSTriviality.Flat
