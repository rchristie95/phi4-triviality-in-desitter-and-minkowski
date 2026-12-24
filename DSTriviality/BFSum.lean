module

public import Mathlib

/-!
# Riemann sums over the half-space with the weight `z⁻⁴ ω^{2q}`

`ω(y) = 2 y₃ / (1 + |y|²)`.  For `q > 3/2` the sums `L⁻⁴ ∑ z⁻⁴ ω^{2q}` over the points `x/L` of the half-space are bounded, uniformly in `L` (`hs_sum`), and the part outside a compact
set is small, uniformly in `L` (`hs_tail`).  With `r = min(2q, 4)` the weight is at most `16 ∏ᵢ κᵢ(|yᵢ|)`, with `κ₀ = κ₁ = κ₂ = (1 + t²)^{-r/4}` and `κ₃ = t^{r-4} (1 + t²)^{-r/4}`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

namespace DSTriviality.BF

/-! ### One variable -/

/-- Nonnegative, decreasing and integrable. -/
structure Dec (k : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t → 0 ≤ k t
  anti : AntitoneOn k (Set.Ioi 0)
  int : IntegrableOn k (Set.Ioi 0)

lemma Dec.sum {k : ℝ → ℝ} (h : Dec k) {a : ℝ} (ha : 0 < a) {s : Finset ℕ} (hs : ∀ m ∈ s, 1 ≤ m) {E : Set ℝ} (hE : MeasurableSet E) (E0 : E ⊆ Set.Ioi 0)
    (sub : ∀ m ∈ s, Set.Ioc (a * (m - 1)) (a * m) ⊆ E) : ∑ m ∈ s, a * k (a * m) ≤ ∫ t in E, k t := by
  have iE : IntegrableOn k E := h.int.mono_set E0
  have one : ∀ m ∈ s, a * k (a * m) ≤ ∫ t in Set.Ioc (a * (m - 1)) (a * m), k t := fun m hm => by
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hs m hm
    have v : volume.real (Set.Ioc (a * ((m : ℝ) - 1)) (a * m)) = a := by rw [Real.volume_real_Ioc_of_le (by nlinarith)]; ring
    have c : ∫ _t in Set.Ioc (a * ((m : ℝ) - 1)) (a * m), k (a * m) = a * k (a * m) := by rw [setIntegral_const, v, smul_eq_mul]
    rw [← c]
    refine setIntegral_mono_on (integrableOn_const (by simp)) (iE.mono_set (sub m hm)) measurableSet_Ioc fun t ht => ?_
    exact h.anti (E0 (sub m hm ht)) (Set.mem_Ioi.2 (by positivity)) ht.2
  refine (sum_le_sum one).trans ?_
  rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) ?_ fun m hm => iE.mono_set (sub m hm)]
  · exact setIntegral_mono_set iE ((ae_restrict_iff' hE).2 (ae_of_all _ fun t ht => h.nonneg t (le_of_lt (E0 ht)))) (ae_of_all _ (Set.iUnion₂_subset sub))
  · intro m _ n _ mn
    rw [Function.onFun, Set.disjoint_left]
    rintro t ⟨t1, t2⟩ ⟨t3, t4⟩
    rcases lt_or_gt_of_ne mn with l | l
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast l
      nlinarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast l
      nlinarith

/-- Near `0` or far away. -/
def bad (n : ℕ) (t : ℝ) : Prop := t ≤ 1 / (n + 1) ∨ (n + 1 : ℝ) < t

lemma Dec.tail {k : ℝ → ℝ} (h : Dec k) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ s : Finset ℕ, (∀ m ∈ s, 1 ≤ m ∧ bad n (a * m)) → ∑ m ∈ s, a * k (a * m) ≤ ε := by
  set E : ℕ → Set ℝ := fun n => Set.Ioc 0 (1 / (n + 1 : ℝ)) ∪ Set.Ioi (n : ℝ) with hE
  have E0 : ∀ n, E n ⊆ Set.Ioi 0 := fun n t ht => by
    rcases ht with ht | ht
    · exact ht.1
    · exact lt_of_le_of_lt (Nat.cast_nonneg n) (Set.mem_Ioi.1 ht)
  have mE : ∀ n, MeasurableSet (E n) := fun n => measurableSet_Ioc.union measurableSet_Ioi
  have aE : Antitone E := fun m n mn t ht => by
    have mn' : (m : ℝ) ≤ n := by exact_mod_cast mn
    rcases ht with ht | ht
    · exact Or.inl ⟨ht.1, ht.2.trans (one_div_le_one_div_of_le (by positivity) (by linarith))⟩
    · exact Or.inr (lt_of_le_of_lt mn' ht)
  have iE : ⋂ n, E n = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun t ht => ?_
    rw [Set.mem_iInter] at ht
    have t0 : 0 < t := E0 0 (ht 0)
    obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
    have h1 : t < n := (le_max_left _ _).trans_lt hn
    have h2 : 1 / t < n := (le_max_right _ _).trans_lt hn
    rcases ht n with k' | k'
    · have : t * (n + 1) ≤ 1 := by
        have := k'.2
        rwa [le_div_iff₀ (by positivity)] at this
      rw [div_lt_iff₀ t0] at h2
      nlinarith
    · exact absurd k' (not_lt.2 h1.le)
  have l := tendsto_setIntegral_of_antitone (μ := volume) (f := k) mE aE ⟨0, h.int.mono_set (E0 0)⟩
  rw [iE, setIntegral_empty] at l
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (l.eventually (gt_mem_nhds hε))
  refine ⟨n₀, fun n hn a a0 a1 s hs => (h.sum a0 (fun m hm => (hs m hm).1) (mE n) (E0 n) fun m hm t ht => ?_).trans (hn₀ n hn).le⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (hs m hm).1
  have t0 : 0 < t := lt_of_le_of_lt (by nlinarith) ht.1
  rcases (hs m hm).2 with b | b
  · exact Or.inl ⟨t0, ht.2.trans b⟩
  · refine Or.inr ?_
    have := ht.1
    change (n : ℝ) < t
    nlinarith

lemma abs_sum {f : ℕ → ℝ} (f0 : ∀ m, 0 ≤ f m) (s : Finset ℤ) : ∑ j ∈ s, f j.natAbs ≤ 2 * ∑ m ∈ s.image Int.natAbs, f m := by
  rw [← sum_fiberwise_of_maps_to (g := Int.natAbs) (t := s.image Int.natAbs) fun j hj => mem_image_of_mem _ hj, mul_sum]
  refine sum_le_sum fun m _ => ?_
  have : ∑ j ∈ s with j.natAbs = m, f j.natAbs = ({j ∈ s | j.natAbs = m}).card * f m := by
    rw [sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul]
  rw [this]
  refine mul_le_mul_of_nonneg_right ?_ (f0 m)
  have : ({j ∈ s | j.natAbs = m} : Finset ℤ) ⊆ {(m : ℤ), -(m : ℤ)} := fun j hj => by
    have := (mem_filter.1 hj).2
    simp only [mem_insert, mem_singleton]; omega
  exact_mod_cast (card_le_card this).trans card_le_two

lemma Dec.sumZ {k : ℝ → ℝ} (h : Dec k) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ s : Finset ℤ, ∑ j ∈ s, a * k (a * j.natAbs) ≤ M := by
  have i0 : 0 ≤ ∫ t in Set.Ioi 0, k t := setIntegral_nonneg measurableSet_Ioi fun t ht => h.nonneg t (le_of_lt ht)
  have k0 := h.nonneg 0 le_rfl
  refine ⟨2 * (k 0 + ∫ t in Set.Ioi 0, k t), by positivity, fun a a0 a1 s => ?_⟩
  have f0 : ∀ m : ℕ, 0 ≤ a * k (a * m) := fun m => mul_nonneg a0.le (h.nonneg _ (by positivity))
  refine (abs_sum f0 s).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have sub : s.image Int.natAbs ⊆ insert 0 ((s.image Int.natAbs).erase 0) := fun m hm => by
    by_cases k : m = 0
    · simp [k]
    · exact mem_insert_of_mem (mem_erase.2 ⟨k, hm⟩)
  refine (sum_le_sum_of_subset_of_nonneg sub fun m _ _ => f0 m).trans ?_
  rw [sum_insert (by simp)]
  refine add_le_add ?_ (h.sum a0 (fun m hm => Nat.one_le_iff_ne_zero.2 (mem_erase.1 hm).1) measurableSet_Ioi subset_rfl fun m hm t ht => ?_)
  · rw [Nat.cast_zero, mul_zero]; exact mul_le_of_le_one_left k0 a1
  · have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mem_erase.1 hm).1
    exact lt_of_le_of_lt (mul_nonneg a0.le (sub_nonneg.2 this)) ht.1

lemma Dec.tailZ {k : ℝ → ℝ} (h : Dec k) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ s : Finset ℤ, (∀ j ∈ s, j ≠ 0 ∧ bad n (a * j.natAbs)) → ∑ j ∈ s, a * k (a * j.natAbs) ≤ ε := by
  obtain ⟨n₀, H⟩ := h.tail (half_pos hε)
  refine ⟨n₀, fun n hn a a0 a1 s hs => ?_⟩
  refine (abs_sum (f := fun m => a * k (a * m)) (fun m => mul_nonneg a0.le (h.nonneg _ (by positivity))) s).trans ?_
  have := H n hn a a0 a1 (s.image Int.natAbs) fun m hm => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hm
    exact ⟨Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (hs j hj).1), (hs j hj).2⟩
  linarith

/-! ### The two factors -/

noncomputable def ka (r t : ℝ) : ℝ := (1 + t ^ 2) ^ (-(r / 4))
noncomputable def kb (r t : ℝ) : ℝ := t ^ (r - 4) * (1 + t ^ 2) ^ (-(r / 4))

lemma ka_anti {r : ℝ} (hr : 0 < r) : AntitoneOn (ka r) (Set.Ioi 0) := fun s hs t _ st =>
  Real.rpow_le_rpow_of_nonpos (by positivity) (by have : (0 : ℝ) < s := hs; nlinarith) (by linarith)

lemma ka_dec {r : ℝ} (hr : 3 < r) : Dec (ka r) := by
  refine ⟨fun t _ => by unfold ka; positivity, ka_anti (by linarith), ?_⟩
  have := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := r / 2) (by rw [Module.finrank_self]; push_cast; linarith)
  refine (this.congr (ae_of_all _ fun t => ?_)).integrableOn
  unfold ka
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]; congr 1; ring

lemma kb_dec {r : ℝ} (hr : 3 < r) (h4 : r ≤ 4) : Dec (kb r) := by
  have c1 : ∀ t : ℝ, 0 < t → (1 + t ^ 2) ^ (-(r / 4)) ≤ 1 := fun t _ => Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by linarith)
  refine ⟨fun t ht => by unfold kb; positivity, fun s hs t ht st => ?_, ?_⟩
  · have s0 : (0 : ℝ) < s := hs
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos s0 st (by linarith)) (ka_anti (by linarith) hs ht st) (by positivity) (by positivity)
  · have m : ∀ S : Set ℝ, AEStronglyMeasurable (kb r) (volume.restrict S) := fun S => by
      have : Measurable (kb r) := by unfold kb; fun_prop
      exact this.aestronglyMeasurable
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    refine IntegrableOn.union ?_ ?_
    · have i : IntegrableOn (fun t : ℝ => t ^ (r - 4)) (Set.Ioc 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      refine Integrable.mono' i (m _) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_))
      have t0 := ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold kb; positivity)]
      exact mul_le_of_le_one_right (by positivity) (c1 t t0)
    · have i : IntegrableOn (fun t : ℝ => t ^ (r / 2 - 4)) (Set.Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
      refine Integrable.mono' i (m _) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
      have t0 : 0 < t := lt_trans one_pos ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold kb; positivity)]
      unfold kb
      have e : t ^ (r / 2 - 4) = t ^ (r - 4) * (t ^ 2) ^ (-(r / 4)) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul t0.le, ← Real.rpow_add t0]; congr 1; push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (by positivity)

/-! ### Four variables -/

/-- `ω(y) = 2 y₃ / (1 + |y|²)`. -/
noncomputable def om (y : Fin 4 → ℝ) : ℝ := 2 * y 3 / (1 + ∑ i, y i ^ 2)

lemma om_pos {y : Fin 4 → ℝ} (h : 0 < y 3) : 0 < om y := by
  have : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold om; positivity

lemma om_le {y : Fin 4 → ℝ} : om y ≤ 1 := by
  have : y 3 ^ 2 ≤ ∑ i, y i ^ 2 := single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 3)
  unfold om
  rw [div_le_one (by nlinarith [sq_nonneg (y 3)])]
  nlinarith [sq_nonneg (y 3 - 1)]

/-- The factors. -/
noncomputable def kf (r : ℝ) (i : Fin 4) : ℝ → ℝ := if i = 3 then kb r else ka r

lemma kf_dec {r : ℝ} (hr : 3 < r) (h4 : r ≤ 4) (i : Fin 4) : Dec (kf r i) := by
  unfold kf; split_ifs <;> [exact kb_dec hr h4; exact ka_dec hr]

lemma weight_le {q r : ℝ} (hr : 0 < r) (h4 : r ≤ 4) (hq : r ≤ 2 * q) {y : Fin 4 → ℝ} (h : 0 < y 3) : (y 3 ^ 4)⁻¹ * om y ^ (2 * q) ≤ 16 * ∏ i, kf r i |y i| := by
  have S0 : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have o := om_pos h
  have h1 : om y ^ (2 * q) ≤ om y ^ r := Real.rpow_le_rpow_of_exponent_ge o om_le hq
  have p : ∏ i, (1 + y i ^ 2) ≤ (1 + ∑ i, y i ^ 2) ^ 4 := by
    have : ∏ i : Fin 4, (1 + y i ^ 2) ≤ ∏ _i : Fin 4, (1 + ∑ i, y i ^ 2) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
      have := single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      linarith
    simpa using this
  have h2 : (1 + ∑ i, y i ^ 2) ^ (-r) ≤ ∏ i, (1 + y i ^ 2) ^ (-(r / 4)) := by
    rw [Real.finsetProd_rpow _ _ fun i _ => by positivity]
    have e : (1 + ∑ i, y i ^ 2) ^ (-r) = ((1 + ∑ i, y i ^ 2) ^ 4) ^ (-(r / 4)) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos (prod_pos fun i _ => by positivity) p (by linarith)
  have h3 : om y ^ r ≤ 16 * (y 3 ^ r * (1 + ∑ i, y i ^ 2) ^ (-r)) := by
    unfold om
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) h.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv, mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ r ≤ 2 ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h4
      _ = 16 := by norm_num
  have e : ∏ i, kf r i |y i| = y 3 ^ (r - 4) * ∏ i, (1 + y i ^ 2) ^ (-(r / 4)) := by
    simp only [Fin.prod_univ_four, kf, abs_of_pos h]
    simp only [show ((0 : Fin 4) = 3) = False by simp, show ((1 : Fin 4) = 3) = False by simp, show ((2 : Fin 4) = 3) = False by simp, ite_false, ite_true, ka, kb, sq_abs]
    ring
  rw [e]
  have e2 : y 3 ^ (r - 4) = (y 3 ^ 4)⁻¹ * y 3 ^ r := by
    rw [Real.rpow_sub h, show y 3 ^ (4 : ℝ) = y 3 ^ 4 by exact_mod_cast Real.rpow_natCast (y 3) 4]; field_simp
  calc _ ≤ (y 3 ^ 4)⁻¹ * (16 * (y 3 ^ r * (1 + ∑ i, y i ^ 2) ^ (-r))) := mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
    _ ≤ (y 3 ^ 4)⁻¹ * (16 * (y 3 ^ r * ∏ i, (1 + y i ^ 2) ^ (-(r / 4)))) := by gcongr
    _ = _ := by rw [e2]; ring

/-- The term of the sum. -/
noncomputable def tm (q : ℝ) (L : ℕ) (x : Fin 4 → ℤ) : ℝ := (1 / (L : ℝ)) ^ 4 * (((x 3 / L : ℝ) ^ 4)⁻¹ * om (fun i => x i / L) ^ (2 * q))

lemma tm_nonneg (q : ℝ) (L : ℕ) {x : Fin 4 → ℤ} (h : 0 < x 3) : 0 ≤ tm q L x := by
  have : (0 : ℝ) < x 3 := by exact_mod_cast h
  have o : 0 ≤ om fun i => x i / (L : ℝ) := by
    have : 0 ≤ ∑ i, ((x i : ℝ) / L) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    unfold om; positivity
  unfold tm; positivity

lemma tm_le {q r : ℝ} (hr : 0 < r) (h4 : r ≤ 4) (hq : r ≤ 2 * q) {L : ℕ} (hL : 0 < L) {x : Fin 4 → ℤ} (h : 0 < x 3) :
    tm q L x ≤ 16 * ∏ i, (1 / (L : ℝ)) * kf r i (1 / (L : ℝ) * (x i).natAbs) := by
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  have x0 : (0 : ℝ) < x 3 := by exact_mod_cast h
  have := weight_le hr h4 hq (y := fun i => x i / L) (div_pos x0 l)
  have e : ∀ i, 1 / (L : ℝ) * (x i).natAbs = |(x i : ℝ) / L| := fun i => by
    rw [abs_div, abs_of_pos l, Nat.cast_natAbs, Int.cast_abs]; ring
  simp only [e]
  rw [prod_mul_distrib]
  unfold tm
  simp only [prod_const, card_univ, Fintype.card_fin]
  calc _ ≤ (1 / (L : ℝ)) ^ 4 * (16 * ∏ i, kf r i |(x i : ℝ) / L|) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma prod_sum_le {f : Fin 4 → ℤ → ℝ} (f0 : ∀ i j, 0 ≤ f i j) {V : Finset (Fin 4 → ℤ)} {s : Fin 4 → Finset ℤ} (h : ∀ x ∈ V, ∀ i, x i ∈ s i) : ∑ x ∈ V, ∏ i, f i (x i) ≤ ∏ i, ∑ j ∈ s i, f i j := by
  rw [prod_univ_sum]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => Fintype.mem_piFinset.2 (h x hx)) fun x _ _ => prod_nonneg fun i _ => f0 _ _

/-- **The sums are bounded.** -/
theorem hs_sum {q : ℝ} (hq : 3 / 2 < q) : ∃ M : ℝ, 0 ≤ M ∧ ∀ L : ℕ, 0 < L → ∀ V : Finset (Fin 4 → ℤ), (∀ x ∈ V, 0 < x 3) → ∑ x ∈ V, tm q L x ≤ M := by
  set r := min (2 * q) 4 with hr
  have r3 : 3 < r := lt_min (by linarith) (by norm_num)
  have r4 : r ≤ 4 := min_le_right _ _
  have rq : r ≤ 2 * q := min_le_left _ _
  choose M M0 hM using fun i => (kf_dec r3 r4 i).sumZ
  refine ⟨16 * ∏ i, M i, mul_nonneg (by norm_num) (prod_nonneg fun i _ => M0 i), fun L hL V hV => ?_⟩
  have l : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have a0 : 0 < 1 / (L : ℝ) := by positivity
  have a1 : 1 / (L : ℝ) ≤ 1 := (div_le_one (by linarith)).2 l
  have f0 : ∀ i (j : ℤ), 0 ≤ 1 / (L : ℝ) * kf r i (1 / (L : ℝ) * j.natAbs) := fun i j => mul_nonneg a0.le ((kf_dec r3 r4 i).nonneg _ (by positivity))
  refine (sum_le_sum fun x hx => tm_le (by linarith) r4 rq hL (hV x hx)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (prod_sum_le f0 (s := fun i => V.image fun x => x i) fun x hx i => mem_image_of_mem _ hx).trans ?_
  exact Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => f0 i j) fun i _ => hM i _ a0 a1 _

/-- **The sums outside a compact set are small.** -/
theorem hs_tail {q : ℝ} (hq : 3 / 2 < q) {ε : ℝ} (hε : 0 < ε) : ∃ Q : Set (Fin 4 → ℝ), IsCompact Q ∧ Q ⊆ {y | 0 < y 3} ∧ ∀ L : ℕ, 0 < L → ∀ V : Finset (Fin 4 → ℤ), (∀ x ∈ V, 0 < x 3) →
    (∀ x ∈ V, (fun i => (x i : ℝ) / L) ∉ Q) → ∑ x ∈ V, tm q L x ≤ ε := by
  classical
  set r := min (2 * q) 4 with hr
  have r3 : 3 < r := lt_min (by linarith) (by norm_num)
  have r4 : r ≤ 4 := min_le_right _ _
  have rq : r ≤ 2 * q := min_le_left _ _
  choose M M0 hM using fun i => (kf_dec r3 r4 i).sumZ
  set B := ∑ i, M i + 1 with hB
  have B1 : 1 ≤ B := by have : 0 ≤ ∑ i, M i := sum_nonneg fun i _ => M0 i; linarith
  have MB : ∀ i, M i ≤ B := fun i => by have := single_le_sum (f := M) (fun i _ => M0 i) (mem_univ i); linarith
  have δ0 : 0 < ε / (64 * B ^ 3) := by positivity
  choose n₀ hn₀ using fun i => (kf_dec r3 r4 i).tailZ δ0
  set n := ∑ i, n₀ i with hn
  have nn : ∀ i, n₀ i ≤ n := fun i => single_le_sum (f := n₀) (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨Set.univ.pi fun i => if i = 3 then Set.Icc (1 / (n + 1 : ℝ)) (n + 1) else Set.Icc (-(n + 1 : ℝ)) (n + 1), isCompact_univ_pi fun i => by split_ifs <;> exact isCompact_Icc, fun y hy => ?_, fun L hL V hV hVQ => ?_⟩
  · have := hy 3 (Set.mem_univ _)
    simp only [ite_true] at this
    exact lt_of_lt_of_le (by positivity) this.1
  have l : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have a0 : 0 < 1 / (L : ℝ) := by positivity
  have a1 : 1 / (L : ℝ) ≤ 1 := (div_le_one (by linarith)).2 l
  set f : Fin 4 → ℤ → ℝ := fun i j => 1 / (L : ℝ) * kf r i (1 / (L : ℝ) * j.natAbs) with hf
  have f0 : ∀ i j, 0 ≤ f i j := fun i j => mul_nonneg a0.le ((kf_dec r3 r4 i).nonneg _ (by positivity))
  set b : Fin 4 → ℤ → Prop := fun _ j => j ≠ 0 ∧ bad n (1 / (L : ℝ) * j.natAbs) with hb
  have ex : ∀ x ∈ V, ∃ i, b i (x i) := fun x hx => by
    by_contra k
    push_neg at k
    refine hVQ x hx fun i _ => ?_
    have v : 1 / (L : ℝ) * (x i).natAbs = |(x i : ℝ) / L| := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < L), Nat.cast_natAbs, Int.cast_abs]; ring
    have x3 : (0 : ℝ) < x 3 := by exact_mod_cast hV x hx
    have K : x i ≠ 0 → 1 / (n + 1 : ℝ) < |(x i : ℝ) / L| ∧ |(x i : ℝ) / L| ≤ n + 1 := fun h => by
      by_contra q
      refine k i ⟨h, ?_⟩
      rw [v]; unfold bad
      by_contra q'
      push_neg at q'
      exact q q'
    dsimp only
    split_ifs with h
    · subst h
      have := K (hV x hx).ne'
      rw [abs_of_pos (by positivity)] at this
      exact ⟨this.1.le, this.2⟩
    · by_cases z : x i = 0
      · have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [z, Int.cast_zero, zero_div]; constructor <;> linarith
      · exact abs_le.1 (K z).2
  have step : ∑ x ∈ V, ∏ i, f i (x i) ≤ ∑ i, ∑ x ∈ V with b i (x i), ∏ i, f i (x i) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨i, hi⟩ := ex x hx
    have P : 0 ≤ ∏ i, f i (x i) := prod_nonneg fun i _ => f0 _ _
    refine le_trans ?_ (single_le_sum (f := fun i => if b i (x i) then ∏ i, f i (x i) else 0) (fun i _ => by split_ifs <;> [exact P; exact le_rfl]) (mem_univ i))
    simp only [hi, ite_true, le_refl]
  have each : ∀ i, ∑ x ∈ V with b i (x i), ∏ i, f i (x i) ≤ ε / 64 := fun i => by
    refine (prod_sum_le f0 (s := fun j => if j = i then {m ∈ V.image fun x => x j | b i m} else V.image fun x => x j) fun x hx j => ?_).trans ?_
    · obtain ⟨xV, xb⟩ := mem_filter.1 hx
      split_ifs with h
      · subst h; exact mem_filter.2 ⟨mem_image_of_mem _ xV, xb⟩
      · exact mem_image_of_mem _ xV
    · have up : ∀ j, ∑ m ∈ (if j = i then {m ∈ V.image fun x => x j | b i m} else V.image fun x => x j), f j m ≤ if j = i then ε / (64 * B ^ 3) else B := fun j => by
        by_cases h : j = i
        · simp only [h, ite_true]
          exact hn₀ i n (nn i) _ a0 a1 _ fun m hm => (mem_filter.1 hm).2
        · simp only [h, ite_false]
          exact (hM j _ a0 a1 _).trans (MB j)
      refine (Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun m _ => f0 j m) fun j _ => up j).trans_eq ?_
      rw [← mul_prod_erase univ _ (mem_univ i)]
      simp only [ite_true]
      rw [prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.1 hj).1], prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      norm_num
      field_simp
  refine (sum_le_sum fun x hx => tm_le (by linarith) r4 rq hL (hV x hx)).trans ?_
  rw [← mul_sum]
  have := step.trans (sum_le_sum fun i _ => each i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

end DSTriviality.BF
