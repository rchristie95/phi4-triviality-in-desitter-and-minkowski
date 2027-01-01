import RealTime.AdsTFlat

/-!
# Bounds for the covariance of the normalised field on `ℤ⁴`

All are uniform in the coupling up to the critical one.  `cov_far`: the covariance of two test functions at distance `t` is at most a constant times `1/t²`, by the sliding-scale infrared bound.
`slab_le`, `slices_le`: the sum of the two-point function over a thin slab, and the sum of the variances of thin slices of a test function.
-/

open Filter Topology Finset
open scoped NNReal ENNReal
open FlatTriviality DSTriviality DSTriviality.Flat DSTriviality.OS
open DSTriviality.Current (Z4 zb nrm nrm_le mem_zb zb_card le_nrm nrm_sub_le nrm_zero chiB)

namespace RealTime.AdsT

section gen
variable {S : Z4 → ℝ} (S0 : ∀ v, 0 ≤ S v)
include S0

/-- The variance of the field is at least `L⁴ χ(L/2)`. -/
lemma sg_low (L : ℕ) : (L : ℝ) ^ 4 * chiB S (L / 2) ≤ sg S L := by
  set h := L / 2 with hh
  have h2 : (L : ℝ) ≤ 2 * h + 1 := by exact_mod_cast (by omega : L ≤ 2 * h + 1)
  have χ0 : 0 ≤ chiB S h := sum_nonneg fun _ _ => S0 _
  have one : ∀ x ∈ zb h, chiB S h ≤ ∑ y ∈ zb L, S (x - y) := fun x hx => by
    have e : chiB S h = ∑ y ∈ (zb h).image fun v => x - v, S (x - y) := by
      rw [sum_image fun u _ v _ k => sub_right_injective k]
      exact sum_congr rfl fun v _ => by rw [sub_sub_cancel]
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun v hv => ?_) fun _ _ _ => S0 _
    refine mem_zb.2 (nrm_le.2 fun i => ?_)
    have a := nrm_le.1 (mem_zb.1 hx) i
    have b := nrm_le.1 (mem_zb.1 hv) i
    rw [Pi.sub_apply]; omega
  have s := card_nsmul_le_sum _ _ _ one
  rw [zb_card, nsmul_eq_mul] at s
  push_cast at s
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 4) χ0).trans (s.trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (zb_sub (by omega)) fun _ _ _ => sum_nonneg fun _ _ => S0 _

/-- A row of the two-point function in a box, with a condition on the difference. -/
lemma row_le {n : ℕ} {x : Z4} (hx : x ∈ zb n) (P : Z4 → Prop) [DecidablePred P] : ∑ y ∈ zb n, (if P (x - y) then S (x - y) else 0) ≤ ∑ v ∈ zb (2 * n) with P v, S v := by
  rw [sum_filter]
  have e : ∑ y ∈ zb n, (if P (x - y) then S (x - y) else 0) = ∑ v ∈ (zb n).image fun y => x - y, (if P v then S v else 0) := (sum_image (f := fun v => if P v then S v else 0) fun u _ v _ k => sub_right_injective k).symm
  rw [e]
  refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun v hv => ?_) fun v _ _ => by split_ifs <;> [exact S0 _; exact le_rfl]
  have := nrm_sub_le x v
  have a := mem_zb.1 hx
  have b := mem_zb.1 hv
  exact mem_zb.2 (by omega)

/-- A bound for the covariance from the supports. -/
lemma cov_le_sup {L : ℕ} (s0 : 0 < sg S L) {V W : Finset Z4} {F G : Test} (hF : ∀ x ∉ V, F (Flat.pt L x) = 0) (hG : ∀ x ∉ W, G (Flat.pt L x) = 0) {M N s : ℝ}
    (F0 : ∀ y, 0 ≤ F y) (G0 : ∀ y, 0 ≤ G y) (hM : ∀ y, F y ≤ M) (hN : ∀ y, G y ≤ N) (hs : ∀ x y, F (Flat.pt L x) ≠ 0 → G (Flat.pt L y) ≠ 0 → S (x - y) ≤ s) (s1 : 0 ≤ s) :
    cov S L F G ≤ V.card * W.card * (M * N * s) / sg S L := by
  classical
  have M0 := (F0 0).trans (hM 0)
  have N0 := (G0 0).trans (hN 0)
  have a : ∀ x ∉ V ∪ W, F (Flat.pt L x) = 0 := fun x hx => hF x fun k => hx (mem_union_left _ k)
  have b : ∀ x ∉ V ∪ W, G (Flat.pt L x) = 0 := fun x hx => hG x fun k => hx (mem_union_right _ k)
  rw [cov_sum a b]
  refine div_le_div_of_nonneg_right ?_ s0.le
  rw [← sum_subset subset_union_left fun x _ hx => by simp [hF x hx]]
  have row : ∀ x ∈ V, ∑ y ∈ V ∪ W, F (Flat.pt L x) * G (Flat.pt L y) * S (x - y) ≤ W.card * (M * N * s) := fun x _ => by
    rw [← sum_subset subset_union_right fun y _ hy => by simp [hG y hy], ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y _ => ?_
    by_cases k : F (Flat.pt L x) = 0
    · rw [k, zero_mul, zero_mul]; positivity
    by_cases k' : G (Flat.pt L y) = 0
    · rw [k', mul_zero, zero_mul]; positivity
    exact mul_le_mul (mul_le_mul (hM _) (hN _) (G0 _) M0) (hs x y k k') (S0 _) (by positivity)
  refine (sum_le_card_nsmul _ _ _ row).trans_eq ?_
  rw [nsmul_eq_mul, mul_assoc (V.card : ℝ)]

end gen

/-- The lattice points of a cube of the continuum. -/
lemma cube_pts (L : ℕ) (hL : 0 < L) (b : Fin 4 → ℝ) (R : ℕ) (hR : 1 ≤ R) : ∃ W : Finset Z4, (W.card : ℝ) ≤ (3 * (R * L)) ^ 4 ∧ ∀ x : Z4, (∀ i, |Flat.pt L x i - b i| ≤ R) → x ∈ W := by
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  have l1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have r1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine ⟨Fintype.piFinset fun i => Icc ⌈(b i - R) * L⌉ ⌊(b i + R) * L⌋, ?_, fun x hx => Fintype.mem_piFinset.2 fun i => mem_Icc.2 ?_⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod]
    refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin] : ∏ _i : Fin 4, (3 * (R * L) : ℝ) = _)
    rw [Int.card_Icc]
    have h1 := Int.floor_le ((b i + R) * L)
    have h2 := Int.le_ceil ((b i - R) * L)
    have h3 : (1 : ℝ) ≤ R * L := by nlinarith
    rcases le_total (⌊(b i + R) * L⌋ + 1 - ⌈(b i - R) * L⌉) 0 with k | k
    · rw [Int.toNat_of_nonpos k]; push_cast; positivity
    · have : (((⌊(b i + R) * L⌋ + 1 - ⌈(b i - R) * L⌉).toNat : ℤ) : ℝ) = ((⌊(b i + R) * L⌋ + 1 - ⌈(b i - R) * L⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg k]
      rw [Int.cast_natCast] at this
      rw [this]; push_cast; nlinarith
  · have h := abs_le.1 (hx i)
    unfold Flat.pt at h
    have a := h.1
    have c := h.2
    rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ l] at a
    rw [sub_le_iff_le_add, div_le_iff₀ l] at c
    exact ⟨Int.ceil_le.2 a, Int.le_floor.2 (by rw [add_comm]; exact c)⟩

section low
variable {S : Z4 → ℝ} {J c C : ℝ} (H : Low S J c C) (c0 : 0 ≤ c)
include H c0

/-- **Decay at large distance**, uniformly in the coupling. -/
theorem cov_far {L : ℕ} (hL : 2 ≤ L) (s0 : 0 < sg S L) {R : ℕ} (hR : 1 ≤ R) {F G : Test} {M N t : ℝ} (ht : 4 * (R : ℝ) ≤ t) {b : Fin 4 → ℝ} (hb : b 0 = t)
    (F0 : ∀ y, 0 ≤ F y) (G0 : ∀ y, 0 ≤ G y) (hM : ∀ y, F y ≤ M) (hN : ∀ y, G y ≤ N) (hF : ∀ y, F y ≠ 0 → ∀ i, |y i| ≤ R) (hG : ∀ y, G y ≠ 0 → ∀ i, |y i - b i| ≤ R) :
    cov S L F G ≤ 944784 * R ^ 8 * c * M * N / t ^ 2 := by
  have M0 := (F0 0).trans (hM 0)
  have N0 := (G0 0).trans (hN 0)
  have L0 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have R1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have t0 : 4 ≤ t := by linarith
  have tL : 8 ≤ t * L := by nlinarith
  set h := L / 2 with hh
  have h1 : 1 ≤ h := by omega
  have h3 : (L : ℝ) ≤ 3 * h := by exact_mod_cast (by omega : L ≤ 3 * h)
  have h0 : (0 : ℝ) < h := by exact_mod_cast h1
  set r := ⌊t * L / 8⌋₊ with hr
  have r1 : (r : ℝ) ≤ t * L / 8 := Nat.floor_le (by positivity)
  have r2 : t * L / 8 < r + 1 := Nat.lt_floor_add_one _
  have hrr : h ≤ r := Nat.le_floor (by
    have : (h : ℝ) ≤ L / 2 := by
      have : (2 * h : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * h ≤ L)
      linarith
    nlinarith)
  have χ0 := H.chi0 h
  obtain ⟨V, Vc, hV⟩ := cube_pts L (by omega) 0 R hR
  obtain ⟨W, Wc, hW⟩ := cube_pts L (by omega) b R hR
  set s := 144 * c * sg S L / (t ^ 2 * L ^ 8) with hs
  have sn : 0 ≤ s := by positivity
  have key := cov_le_sup H.nonneg s0 (V := V) (W := W) (s := s) (fun x hx => by_contra fun k => hx (hV x fun i => by rw [Pi.zero_apply, sub_zero]; exact hF _ k i)) (fun x hx => by_contra fun k => hx (hW x (hG _ k)))
    F0 G0 hM hN (fun x y kx ky => ?_) sn
  · refine key.trans ?_
    calc _ ≤ (3 * (R * L) : ℝ) ^ 4 * (3 * (R * L)) ^ 4 * (M * N * s) / sg S L := by gcongr
      _ = _ := by rw [hs]; field_simp; ring
  · have a := abs_le.1 (hF _ kx 0)
    have b' := abs_le.1 (hG _ ky 0)
    rw [hb] at b'
    have d : t * L / 2 ≤ (nrm (x - y) : ℝ) := by
      have q : t / 2 ≤ Flat.pt L y 0 - Flat.pt L x 0 := by linarith [a.2, b'.1]
      have e : Flat.pt L y 0 - Flat.pt L x 0 = ((y 0 - x 0 : ℤ) : ℝ) / L := by unfold Flat.pt; push_cast; ring
      rw [e, le_div_iff₀ (by linarith)] at q
      have n1 : ((y 0 - x 0 : ℤ) : ℝ) ≤ ((x - y) 0).natAbs := by
        have : y 0 - x 0 ≤ (((x - y) 0).natAbs : ℤ) := by rw [Pi.sub_apply]; omega
        exact (Int.cast_le (R := ℝ).2 this).trans_eq (Int.cast_natCast _)
      have n2 : (((x - y) 0).natAbs : ℝ) ≤ nrm (x - y) := by exact_mod_cast le_nrm (x - y) 0
      linarith
    have d' : 4 * r ≤ nrm (x - y) := by
      have : (4 * r : ℝ) ≤ nrm (x - y) := by linarith
      exact_mod_cast this
    have f := H.far h1 hrr d'
    have g := sg_low H.nonneg L
    have q1 : t * L / 8 ≤ 2 * r + 1 := by linarith
    have q2 : (4 : ℝ) * (L / 3) ^ 2 * (t * L / 8) ^ 2 * S (x - y) ≤ c * chiB S h := by
      refine le_trans ?_ f
      have := H.nonneg (x - y)
      have : (L / 3 : ℝ) ≤ h := by linarith
      gcongr
    rw [hs, le_div_iff₀ (by positivity)]
    calc S (x - y) * (t ^ 2 * L ^ 8) = 144 * (L ^ 4 * ((4 : ℝ) * (L / 3) ^ 2 * (t * L / 8) ^ 2 * S (x - y))) := by ring
      _ ≤ 144 * (L ^ 4 * (c * chiB S h)) := by gcongr
      _ = 144 * c * (L ^ 4 * chiB S h) := by ring
      _ ≤ _ := by gcongr

omit c0 in
/-- The two-point function summed over a slab. -/
theorem slab_le {h : ℕ} (h1 : 1 ≤ h) (n a : ℕ) : ∑ v ∈ zb n with (v 0).natAbs ≤ a, S v ≤ chiB S h * (16 * c + (2 * a + 1) * (2 * n + 1) ^ 3 / (2 * h) ^ 4) := by
  have h0 : (0 : ℝ) < h := by exact_mod_cast h1
  have χ0 := H.chi0 h
  have near : ∑ v ∈ (zb n).filter (fun v => (v 0).natAbs ≤ a) with nrm v ≤ 4 * h, S v ≤ 16 * c * chiB S h := by
    refine (sum_le_sum_of_subset_of_nonneg (fun v hv => mem_zb.2 (mem_filter.1 hv).2) fun _ _ _ => H.nonneg _ : _ ≤ chiB S (4 * h)).trans ?_
    have := H.up h1 (r := 4 * h) (by omega)
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (show (0 : ℝ) < h ^ 2 by positivity)
    ring
  have far : ∑ v ∈ (zb n).filter (fun v => (v 0).natAbs ≤ a) with ¬ nrm v ≤ 4 * h, S v ≤ ((2 * a + 1) * (2 * n + 1) ^ 3) * (chiB S h / (2 * h) ^ 4) := by
    have one : ∀ v ∈ ((zb n).filter fun v => (v 0).natAbs ≤ a).filter fun v => ¬ nrm v ≤ 4 * h, S v ≤ chiB S h / (2 * h) ^ 4 := fun v hv => by
      have k := (mem_filter.1 hv).2
      have b := chi_ge H.four (r := h) (v := v) (by omega)
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine le_trans ?_ b
      have := H.nonneg v
      gcongr; linarith
    refine (sum_le_card_nsmul _ _ _ one).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have sub : ((zb n).filter (fun v => (v 0).natAbs ≤ a)).filter (fun v => ¬ nrm v ≤ 4 * h) ⊆ Fintype.piFinset fun i : Fin 4 => if i = 0 then Icc (-(a : ℤ)) a else Icc (-(n : ℤ)) n := fun v hv => by
      obtain ⟨p, q⟩ := mem_filter.1 (mem_filter.1 hv).1
      refine Fintype.mem_piFinset.2 fun i => ?_
      split_ifs with k
      · subst k; exact mem_Icc.2 (by omega)
      · have := nrm_le.1 (mem_zb.1 p) i
        exact mem_Icc.2 (by omega)
    have := card_le_card sub
    rw [Fintype.card_piFinset, Fin.prod_univ_four] at this
    simp only [Int.card_Icc, ite_true, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ite_false] at this
    have e : ((a : ℤ) + 1 - -a).toNat * ((n : ℤ) + 1 - -n).toNat * ((n : ℤ) + 1 - -n).toNat * ((n : ℤ) + 1 - -n).toNat = (2 * a + 1) * (2 * n + 1) ^ 3 := by
      rw [show ((a : ℤ) + 1 - -a).toNat = 2 * a + 1 by omega, show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega]; ring
    rw [e] at this
    exact_mod_cast this
  rw [← sum_filter_add_sum_filter_not _ fun v => nrm v ≤ 4 * h]
  refine (add_le_add near far).trans_eq ?_
  ring

end low

end RealTime.AdsT
