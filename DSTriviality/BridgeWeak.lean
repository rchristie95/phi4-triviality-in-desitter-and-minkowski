module

public import DSTriviality.WeakModel

/-!
# The Gaussian limit for a coupling that vanishes faster than the spacing

`weak_free`: `GreenBound α` and `GreenLimit α g` imply `WeakFree α g`, for `α > -1/2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open DSTriviality DSTriviality.Weak4 DSTriviality.PhiFour
open DSTriviality.Sphere (C4 C4_eq tree24 tree24_sum G2 ex_eq)
open DSTriviality.Current (Z4 nrm nrm_le le_nrm)

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace FlatTriviality

lemma one_le_half {N : ℕ} {x : Site} (h : x ∈ half N) : 1 ≤ x 3 := (mem_hf.1 h).2

lemma size_eq (α : ℝ) (x y : Site) : sizeC α x y = Om α x y := rfl

lemma rs_half {N : ℕ} {x y : Site} (hx : x ∈ half N) (hy : y ∈ half N) : rs x y ≤ 2 * N + 1 := by
  refine max_le (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]) ?_
  have : nrm (x - y) ≤ 2 * N := nrm_le.2 fun i => by
    have a := abs_le.1 ((mem_hf.1 hx).1 i)
    have b := abs_le.1 ((mem_hf.1 hy).1 i)
    rw [Pi.sub_apply]; omega
  have : (nrm (x - y) : ℝ) ≤ 2 * N := by exact_mod_cast this
  linarith

/-- The kernel bounds in the box. -/
lemma ker_box {α : ℝ} (hα : -1 / 2 < α) (hg : GreenBound α) : ∃ c₀ A1 A2 A3 : ℝ, 0 < c₀ ∧ 0 < A1 ∧ 0 < A2 ∧ 0 < A3 ∧
    ∀ N : ℕ, Ker (greenC α N) (fun x y : half N => Om α x y) c₀ (A1 * (2 * N + 1) ^ 2) A2 (A3 * (2 * N + 1)) := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨c1, c10, h1⟩ := sum_i hα
  obtain ⟨c2, c20, h2⟩ := sum_ii hα
  obtain ⟨c3, c30, h3⟩ := sum_iii hα
  refine ⟨max c 1, c1, c2, c3, lt_max_of_lt_right one_pos, c10, c20, c30, fun N => ?_⟩
  have z1 : ∀ x : half N, 1 ≤ zz x := fun x => by unfold zz; exact_mod_cast one_le_half x.2
  have R0 : (0:ℝ) ≤ 2 * N + 1 := by positivity
  have S1 : ∀ w ∈ half N, 1 ≤ w 3 := fun w hw => one_le_half hw
  refine ⟨lt_max_of_lt_right one_pos, fun x y => Om_pos α (z1 x) (z1 y), fun x y => Om_symm α _ _, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · refine (hc N x y).trans ?_
    rw [size_eq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Om_pos α (z1 x) (z1 y)).le
  · rw [Finset.sum_coe_sort (half N) fun w => Om α x w * Om α w y]
    exact h1 _ S1 x x.2 y y.2 _ R0 fun v hv w hw => rs_half hv hw
  · rw [Finset.sum_coe_sort (half N) fun w => Om α x w ^ 3 * Om α w y]
    exact h2 _ S1 x x.2 y y.2
  · rw [Finset.sum_coe_sort (half N) fun w => Om α x w ^ 2]
    exact h3 _ S1 x x.2 _ R0 fun w hw => rs_half x.2 hw

open Classical in
lemma sup_sum {N : ℕ} {X : Finset Site} (hX : X ⊆ half N) {u : half N → ℝ} {k : ℝ} (hu : ∀ x : half N, |u x| ≤ if (x : Site) ∈ X then k else 0) {g : Site → ℝ} (g0 : ∀ x ∈ half N, 0 ≤ g x) :
    ∑ x : half N, |u x| * g x ≤ k * ∑ x ∈ X, g x := by
  calc _ ≤ ∑ x : half N, if (x : Site) ∈ X then k * g x else 0 := Finset.sum_le_sum fun x _ => by
        refine (mul_le_mul_of_nonneg_right (hu x) (g0 x x.2)).trans (le_of_eq ?_)
        split_ifs <;> simp
    _ = ∑ x ∈ half N, if x ∈ X then k * g x else 0 := Finset.sum_coe_sort (half N) fun x => if x ∈ X then k * g x else 0
    _ = _ := by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hX, Finset.mul_sum]

/-- The two-point function of the box. -/
noncomputable abbrev Gb (α : ℝ) (N : ℕ) (l : ℝ) (x y : half N) : ℝ := Gt (fun x : half N => siteW α x) (adj N) (greenC α N) l x y

/-- Averages in the box. -/
noncomputable abbrev av (α : ℝ) (N : ℕ) (l : ℝ) (p : (half N → ℝ) → ℝ) : ℝ := avg (fun _ => 4 * l) (fun x : half N => siteW α x - 12 * l * greenC α N x x) (adj N) p

lemma av_two {α : ℝ} {N : ℕ} {l : ℝ} (hl : 0 < l) (u v : half N → ℝ) : av α N l (fun φ => ls u φ * ls v φ) = ∑ x, ∑ y, u x * v y * Gb α N l x y :=
  avg_two (fun _ => by positivity) _ u v

open Classical in
/-- **The estimates in the box.** -/
theorem box_est {α : ℝ} (hα : -1 / 2 < α) (hg : GreenBound α) {K : ℝ} (hK : 1 ≤ K) : ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ (N L : ℕ) (l : ℝ), 0 < l → l * (2 * N + 1) ≤ δ → 1 ≤ L → ∀ X ⊆ half N, Bulk X L K → ∀ M : ℝ, 0 ≤ M → ∀ u v : half N → ℝ,
      (∀ x : half N, |u x| ≤ if (x : Site) ∈ X then M * ((L:ℝ) ^ 3)⁻¹ else 0) → (∀ x : half N, |v x| ≤ if (x : Site) ∈ X then M * ((L:ℝ) ^ 3)⁻¹ else 0) →
      |∑ x, ∑ y, u x * v y * Gb α N l x y - ∑ x, ∑ y, u x * v y * greenC α N x y| ≤ c * (l * (2 * N + 1)) ^ 2 * M ^ 2 ∧
      av α N l (fun φ => ls u φ ^ 2) ≤ c * M ^ 2 ∧
      ((∀ x, 0 ≤ u x) → |3 * av α N l (fun φ => ls u φ ^ 2) ^ 2 - av α N l fun φ => ls u φ ^ 4| ≤ c * (l * L) * M ^ 4) := by
  obtain ⟨c₀, A1, A2, A3, h0, h1, h2, h3, ker⟩ := ker_box hα hg
  obtain ⟨d, d0, two⟩ := two_sum hα hK
  obtain ⟨q, q0, qua⟩ := quart_sum hα hK
  set P := 6144 * c₀ ^ 4 * A2 * A1 with hP
  set Q := 48 * c₀ ^ 2 * A3 with hQ
  have P0 : 0 < P := by positivity
  have Q0 : 0 < Q := by positivity
  set e := 3072 * c₀ ^ 5 * A2 * A1 with he
  have e0 : 0 < e := by positivity
  set δ := 1 / (1 + P + Q) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ * (1 + P + Q) = 1 := by rw [hδ]; field_simp
  refine ⟨e * d + 2 * c₀ * d + 24 * (2 * c₀) ^ 4 * q, δ, by positivity, δ0, fun N L l l0 hl L1 X hX B M M0 u v hu hv => ?_⟩
  set R : ℝ := 2 * N + 1 with hR
  have R0 : 0 < R := by positivity
  have s0 : 0 < l * R := by positivity
  have L0 : (0:ℝ) < L := by exact_mod_cast L1
  have W := weak_prop (free_box α N) (ker N) l0
    (calc _ = P * (l * R) ^ 2 := by ring
      _ ≤ P * (δ * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ P0.le
          rw [sq]; exact mul_le_mul hl (hl.trans (by nlinarith)) s0.le δ0.le
      _ ≤ 1 := by nlinarith)
    (calc _ = Q * (l * R) := by ring
      _ ≤ Q * δ := mul_le_mul_of_nonneg_left hl Q0.le
      _ ≤ 1 := by nlinarith)
  set k := M * ((L:ℝ) ^ 3)⁻¹ with hk
  have k0 : 0 ≤ k := by positivity
  have z1 : ∀ x ∈ half N, 1 ≤ zz x := fun x hx => by unfold zz; exact_mod_cast one_le_half hx
  have X1 : ∀ x ∈ X, 1 ≤ x 3 := fun x hx => one_le_half (hX hx)
  have O0 : ∀ x ∈ half N, ∀ y ∈ half N, 0 ≤ Om α x y := fun x hx y hy => (Om_pos α (z1 x hx) (z1 y hy)).le
  have dbl : ∀ u v : half N → ℝ, (∀ x : half N, |u x| ≤ if (x : Site) ∈ X then k else 0) → (∀ x : half N, |v x| ≤ if (x : Site) ∈ X then k else 0) →
      ∑ x : half N, ∑ y : half N, |u x| * |v y| * Om α x y ≤ d * M ^ 2 := fun u v hu hv => by
    calc _ = ∑ x : half N, |u x| * ∑ y : half N, |v y| * Om α x y := Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ x : half N, |u x| * (k * ∑ y ∈ X, Om α x y) := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sup_sum hX hv fun y hy => O0 x x.2 y hy) (abs_nonneg _)
      _ ≤ k * ∑ x ∈ X, k * ∑ y ∈ X, Om α x y := sup_sum hX hu (g := fun x => k * ∑ y ∈ X, Om α x y) fun x hx => mul_nonneg k0 (Finset.sum_nonneg fun y hy => O0 x hx y (hX hy))
      _ = k ^ 2 * ∑ y ∈ X, ∑ x ∈ X, Om α x y := by rw [← Finset.mul_sum, Finset.sum_comm]; ring
      _ ≤ k ^ 2 * (d * (L:ℝ) ^ 6) := mul_le_mul_of_nonneg_left (two L L1 X X1 B) (sq_nonneg k)
      _ = _ := by rw [hk]; field_simp
  have l4 : ∀ _ : half N, 0 < 4 * l := fun _ => by positivity
  have c1 : e * d ≤ e * d + 2 * c₀ * d + 24 * (2 * c₀) ^ 4 * q := by have : 0 ≤ 2 * c₀ * d + 24 * (2 * c₀) ^ 4 * q := by positivity
                                                                     linarith
  have c2 : 2 * c₀ * d ≤ e * d + 2 * c₀ * d + 24 * (2 * c₀) ^ 4 * q := by have : 0 ≤ e * d + 24 * (2 * c₀) ^ 4 * q := by positivity
                                                                          linarith
  have c3 : 24 * (2 * c₀) ^ 4 * q ≤ e * d + 2 * c₀ * d + 24 * (2 * c₀) ^ 4 * q := by have : 0 ≤ e * d + 2 * c₀ * d := by positivity
                                                                                     linarith
  refine ⟨?_, ?_, fun u0 => ?_⟩
  · calc _ = |∑ x, ∑ y, u x * v y * (Gb α N l x y - greenC α N x y)| := by simp only [mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ x : half N, ∑ y : half N, |u x| * |v y| * (e * (l * R) ^ 2 * Om α x y) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
          rw [abs_mul (u x * v y), abs_mul (u x)]
          refine mul_le_mul_of_nonneg_left (((W x y).1).trans (le_of_eq ?_)) (by positivity)
          rw [he]; ring
      _ = e * (l * R) ^ 2 * ∑ x : half N, ∑ y : half N, |u x| * |v y| * Om α x y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ e * (l * R) ^ 2 * (d * M ^ 2) := mul_le_mul_of_nonneg_left (dbl u v hu hv) (by positivity)
      _ = e * d * ((l * R) ^ 2 * M ^ 2) := by ring
      _ ≤ _ * ((l * R) ^ 2 * M ^ 2) := mul_le_mul_of_nonneg_right c1 (by positivity)
      _ = _ := by ring
  · simp only [sq (ls u _)]
    rw [av_two l0]
    calc _ ≤ ∑ x : half N, ∑ y : half N, |u x| * |u y| * (2 * c₀ * Om α x y) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          rw [← abs_mul (u x)]
          exact mul_le_mul (le_abs_self _) (W x y).2 (Gt_nn (free_box α N) l0 x y) (abs_nonneg _)
      _ = 2 * c₀ * ∑ x : half N, ∑ y : half N, |u x| * |u y| * Om α x y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 2 * c₀ * (d * M ^ 2) := mul_le_mul_of_nonneg_left (dbl u u hu hu) (by positivity)
      _ = 2 * c₀ * d * M ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c2 (sq_nonneg M)
  · have cu : ∑ x, ∑ y, ∑ z, ∑ w, u x * u y * u z * u w * -C4 l (fun x : half N => siteW α x - 12 * l * greenC α N x x) (adj N) x y z w
        = 3 * av α N l (fun φ => ls u φ ^ 2) ^ 2 - av α N l fun φ => ls u φ ^ 4 := by
      simp only [C4_eq]
      rw [cum4 l4]
      have e2 : ∀ φ : half N → ℝ, (∑ x, u x * φ x) * ∑ x, u x * φ x = ls u φ ^ 2 := fun φ => (sq _).symm
      have e4 : ∀ φ : half N → ℝ, (∑ x, u x * φ x) * (∑ x, u x * φ x) * (∑ x, u x * φ x) * ∑ x, u x * φ x = ls u φ ^ 4 := fun φ => by unfold ls; ring
      simp only [e4]
      simp only [e2]; ring
    have T := tree24_sum l0 (adj_nn N) (adj_symm N) (fun x : half N => siteW α x - 12 * l * greenC α N x x) u0
    have T0 : 0 ≤ ∑ x, ∑ y, ∑ z, ∑ w, u x * u y * u z * u w * -C4 l (fun x : half N => siteW α x - 12 * l * greenC α N x x) (adj N) x y z w :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (u0 x) (u0 y)) (u0 z)) (u0 w)) (tree24 l0 (adj_nn N) (adj_symm N) _ x y z w).1
    rw [cu] at T T0
    rw [abs_of_nonneg T0]
    refine T.trans ?_
    have ge : ∀ x y, G2 l (fun x : half N => siteW α x - 12 * l * greenC α N x x) (adj N) x y = Gb α N l x y := fun x y => ex_eq _ _ _ _
    simp only [ge]
    have r : ∀ w : half N, (∑ x, u x * Gb α N l x w) ^ 4 ≤ (2 * c₀ * M) ^ 4 * (((L:ℝ) ^ 3)⁻¹ * ∑ x ∈ X, Om α x w) ^ 4 := fun w => by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => mul_nonneg (u0 x) (Gt_nn (free_box α N) l0 x w)) ?_ 4
      calc _ ≤ ∑ x : half N, |u x| * (2 * c₀ * Om α x w) := Finset.sum_le_sum fun x _ => mul_le_mul (le_abs_self _) (W x w).2 (Gt_nn (free_box α N) l0 x w) (abs_nonneg _)
        _ ≤ k * ∑ x ∈ X, 2 * c₀ * Om α x w := sup_sum hX hu (g := fun x => 2 * c₀ * Om α x w) fun x hx => mul_nonneg (by positivity) (O0 x hx w w.2)
        _ = _ := by rw [← Finset.mul_sum, hk]; ring
    calc _ ≤ 24 * l * ∑ w : half N, (2 * c₀ * M) ^ 4 * (((L:ℝ) ^ 3)⁻¹ * ∑ x ∈ X, Om α x w) ^ 4 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => r w) (by positivity)
      _ = 24 * l * ((2 * c₀ * M) ^ 4 * ∑ w ∈ half N, (((L:ℝ) ^ 3)⁻¹ * ∑ x ∈ X, Om α x w) ^ 4) := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort (half N) fun w => (((L:ℝ) ^ 3)⁻¹ * ∑ x ∈ X, Om α x w) ^ 4]
      _ ≤ 24 * l * ((2 * c₀ * M) ^ 4 * (q * L)) := by
          have := qua L L1 X (half N) X1 (fun w hw => one_le_half hw) B
          gcongr
      _ = 24 * (2 * c₀) ^ 4 * q * (l * L * M ^ 4) := by ring
      _ ≤ _ * (l * L * M ^ 4) := mul_le_mul_of_nonneg_right c3 (by positivity)
      _ = _ := by ring

/-! ### Test functions -/

/-- The weight of `φ_x` in the smeared field. -/
noncomputable def ws (a : ℝ) (f : (Fin 4 → ℝ) → ℝ) (x : Site) : ℝ := a ^ 4 * (pt a x 3 ^ 4)⁻¹ * f (pt a x) * (pt a x 3 / a)

lemma ads_ls (a : ℝ) (N : ℕ) (f : (Fin 4 → ℝ) → ℝ) (φ : half N → ℝ) : adsField a N f φ = ls (fun x : half N => ws a f x) φ :=
  Finset.sum_congr rfl fun x _ => by unfold ws; ring

/-- The scale of the spacing `a`. -/
noncomputable def sc (a : ℝ) : ℕ := ⌈1 / a⌉₊

lemma sc_le {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) : 1 ≤ sc a ∧ 1 / a ≤ sc a ∧ (sc a : ℝ) ≤ 2 / a := by
  have h : 1 ≤ 1 / a := (one_le_div a0).2 a1
  refine ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _, ?_⟩
  have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 1 / a)
  have e : 2 / a = 1 / a + 1 / a := by ring
  rw [e]; exact this.le.trans (by linarith)

/-- The points where `f` is not zero lie in the bulk, and the weights are of order `L⁻³`. -/
lemma supp_bulk {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) : ∃ K M : ℝ, 1 ≤ K ∧ 0 ≤ M ∧ ∀ a, 0 < a → a ≤ 1 → ∀ x : Site, f (pt a x) ≠ 0 →
    rs (oo (sc a)) x ≤ K * sc a ∧ (sc a : ℝ) ≤ K * zz x ∧ |ws a f x| ≤ M * ((sc a : ℝ) ^ 3)⁻¹ := by
  obtain ⟨fc, fs, fi⟩ := hf
  obtain ⟨M0, hM0⟩ := fs.exists_bound_of_continuous fc
  obtain ⟨R, hR⟩ := fs.isCompact.isBounded.exists_norm_le
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ tsupport f, δ ≤ y 3 := by
    rcases (tsupport f).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨y, hy, h⟩ := fs.isCompact.exists_isMinOn h (continuous_apply (3 : Fin 4)).continuousOn
      exact ⟨y 3, fi hy, fun z hz => h hz⟩
  have Mn : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  refine ⟨|R| + 2 + 2 / δ, 8 * M0 / δ ^ 3, by have : 0 ≤ |R| + 2 / δ := by positivity
                                              linarith, by positivity, fun a a0 a1 x hx => ?_⟩
  have mem := subset_tsupport f hx
  obtain ⟨L1, L2, L3⟩ := sc_le a0 a1
  set L := sc a
  have L0 : (1:ℝ) ≤ L := by exact_mod_cast L1
  have x3 : δ ≤ a * x 3 := hδ _ mem
  have xi : ∀ i, |a * (x i : ℝ)| ≤ |R| := fun i => ((norm_le_pi_norm (pt a x) i).trans (hR _ mem)).trans (le_abs_self R)
  have xb : ∀ i, |(x i : ℝ)| ≤ |R| * L := fun i => by
    have := xi i
    rw [abs_mul, abs_of_pos a0] at this
    calc |(x i : ℝ)| = (a * |(x i : ℝ)|) * (1 / a) := by field_simp
      _ ≤ |R| * L := mul_le_mul this L2 (by positivity) (abs_nonneg _)
  have dn : 0 ≤ 2 / δ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine max_le (by nlinarith [mul_nonneg (abs_nonneg R) (by linarith : (0:ℝ) ≤ L), mul_nonneg dn (by linarith : (0:ℝ) ≤ L)]) ?_
    have : (nrm (oo L - x) : ℝ) ≤ (|R| + 1) * L := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty fun i => ((oo L - x) i).natAbs
      have hi : nrm (oo L - x) = ((oo L - x) i).natAbs := hi
      rw [hi, Nat.cast_natAbs, Pi.sub_apply]
      push_cast
      refine (abs_sub _ _).trans ?_
      have h1 : |((oo L i : ℤ) : ℝ)| ≤ L := by unfold oo; split_ifs <;> simp
      linarith [xb i]
    nlinarith [mul_nonneg dn (by linarith : (0:ℝ) ≤ L)]
  · have h1 : (L:ℝ) ≤ 2 / δ * x 3 := by
      refine L3.trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ a0 δ0]; nlinarith
    have h2 : (0:ℝ) < x 3 := by
      have := δ0.trans_le x3
      exact (mul_pos_iff_of_pos_left a0).1 this
    unfold zz
    nlinarith [mul_nonneg (abs_nonneg R) h2.le]
  · set t : ℝ := a * x 3 with ht
    have t0 : 0 < t := δ0.trans_le x3
    have e : ws a f x = a ^ 3 * (t ^ 3)⁻¹ * f (pt a x) := by
      unfold ws; rw [show pt a x 3 = t from rfl]; field_simp
    have aL : a ≤ 2 * (L:ℝ)⁻¹ := by
      rw [le_div_iff₀ a0] at L3
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]; linarith
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (2 * (L:ℝ)⁻¹) ^ 3 * (δ ^ 3)⁻¹ * M0 := by
          have := hM0 (pt a x)
          rw [Real.norm_eq_abs] at this
          gcongr
      _ = _ := by field_simp; ring

/-! ### The limits -/

lemma weakE_gib (α : ℝ) (N : ℕ) {l : ℝ} (hl : 0 < l) (F : (half N → ℝ) → ℂ) :
    weakE α N l F = ∫ φ, F φ ∂(gib (fun _ => 4 * l) (fun x : half N => siteW α x - 12 * l * greenC α N x x) (adj N)) := by
  rw [gib_int fun _ => by positivity]
  unfold weakE
  simp only [weak_weight]
  rw [integral_complex_ofReal, div_eq_inv_mul, Complex.real_smul, Complex.ofReal_inv]
  simp only [Complex.real_smul]

/-- What holds from some step on. -/
lemma ev_good {a : ℕ → ℝ} {N : ℕ → ℕ} (h : Boxes a N) {l : ℕ → ℝ} (l0 : ∀ n, 0 < l n) (hl : Tendsto (fun n => l n * N n) atTop (𝓝 0)) {δ : ℝ} (δ0 : 0 < δ) :
    ∀ᶠ n in atTop, a n ≤ 1 ∧ l n * (2 * N n + 1) ≤ δ ∧ l n * (2 * N n + 1) ≤ 3 * (l n * N n) ∧ l n * sc (a n) ≤ 2 * (l n * N n) := by
  obtain ⟨a0, a1, a2⟩ := h
  filter_upwards [a1.eventually_le_const one_pos, a2.eventually_ge_atTop 1, hl.eventually_le_const (by positivity : 0 < δ / 3)] with n h1 h2 h3
  have p := a0 n
  have q := l0 n
  have N1 : (1:ℝ) ≤ N n := by nlinarith [(Nat.cast_nonneg (N n) : (0:ℝ) ≤ N n)]
  have t : l n * (2 * N n + 1) ≤ 3 * (l n * N n) := by nlinarith
  refine ⟨h1, by linarith, t, ?_⟩
  have := (sc_le p h1).2.2
  have : (sc (a n) : ℝ) ≤ 2 * N n := this.trans (by rw [div_le_iff₀ p]; nlinarith)
  nlinarith

/-- The covariances converge. -/
lemma cov_lim {α : ℝ} (hα : -1 / 2 < α) (hg : GreenBound α) {a : ℕ → ℝ} {N : ℕ → ℕ} (h : Boxes a N) {l : ℕ → ℝ} (l0 : ∀ n, 0 < l n) (hl : Tendsto (fun n => l n * N n) atTop (𝓝 0))
    {f f' : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hf' : Inside f') :
    Tendsto (fun n => ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) f' y * Gb α (N n) (l n) x y
      - ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) f' y * greenC α (N n) x y) atTop (𝓝 0) := by
  classical
  obtain ⟨K, M, K1, M0, hK⟩ := supp_bulk hf
  obtain ⟨K', M', K1', M0', hK'⟩ := supp_bulk hf'
  obtain ⟨c, δ, c0, δ0, H⟩ := box_est hα hg (K := K + K') (by linarith)
  have lim : Tendsto (fun n => c * (3 * (l n * N n)) ^ 2 * (M + M') ^ 2) atTop (𝓝 0) := by
    have := (((hl.const_mul 3).pow 2).const_mul c).mul_const ((M + M') ^ 2); simpa using this
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [ev_good h l0 hl δ0] with n ⟨a1, h1, h2, _⟩
  have a0 := h.1 n
  have L1 := (sc_le a0 a1).1
  have Lp : (0:ℝ) ≤ sc (a n) := Nat.cast_nonneg _
  set X := (half (N n)).filter fun x => f (pt (a n) x) ≠ 0 ∨ f' (pt (a n) x) ≠ 0
  have zp : ∀ x ∈ X, 0 ≤ zz x := fun x hx => by have := one_le_half (Finset.mem_filter.1 hx).1; unfold zz; exact_mod_cast (by omega : 0 ≤ x 3)
  have B : Bulk X (sc (a n)) (K + K') := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> have z := zp x hx <;> rcases (Finset.mem_filter.1 hx).2 with k | k
    · have := (hK _ a0 a1 x k).1; nlinarith
    · have := (hK' _ a0 a1 x k).1; nlinarith
    · have := (hK _ a0 a1 x k).2.1; nlinarith
    · have := (hK' _ a0 a1 x k).2.1; nlinarith
  have i0 : 0 ≤ ((sc (a n) : ℝ) ^ 3)⁻¹ := by positivity
  have u1 : ∀ x : half (N n), |ws (a n) f x| ≤ if (x : Site) ∈ X then (M + M') * ((sc (a n) : ℝ) ^ 3)⁻¹ else 0 := fun x => by
    by_cases k : f (pt (a n) x) = 0
    · have : ws (a n) f x = 0 := by unfold ws; rw [k]; ring
      rw [this, abs_zero]; split_ifs <;> positivity
    · rw [ite_eq_left (Finset.mem_filter.2 ⟨x.2, Or.inl k⟩)]
      exact (hK _ a0 a1 x k).2.2.trans (mul_le_mul_of_nonneg_right (by linarith) i0)
  have u2 : ∀ x : half (N n), |ws (a n) f' x| ≤ if (x : Site) ∈ X then (M + M') * ((sc (a n) : ℝ) ^ 3)⁻¹ else 0 := fun x => by
    by_cases k : f' (pt (a n) x) = 0
    · have : ws (a n) f' x = 0 := by unfold ws; rw [k]; ring
      rw [this, abs_zero]; split_ifs <;> positivity
    · rw [ite_eq_left (Finset.mem_filter.2 ⟨x.2, Or.inr k⟩)]
      exact (hK' _ a0 a1 x k).2.2.trans (mul_le_mul_of_nonneg_right (by linarith) i0)
  have E := (H (N n) (sc (a n)) (l n) (l0 n) h1 L1 X (Finset.filter_subset _ _) B (M + M') (by linarith) _ _ u1 u2).1
  rw [Real.norm_eq_abs]
  refine E.trans ?_
  have : 0 ≤ l n * (2 * N n + 1) := mul_nonneg (l0 n).le (by positivity)
  gcongr

/-- One test function: the characteristic function is close to a Gaussian one. -/
lemma one_gauss {α : ℝ} (hα : -1 / 2 < α) (hg : GreenBound α) {a : ℕ → ℝ} {N : ℕ → ℕ} (h : Boxes a N) {l : ℕ → ℝ} (l0 : ∀ n, 0 < l n) (hl : Tendsto (fun n => l n * N n) atTop (𝓝 0))
    {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) :
    Tendsto (fun n => weakE α (N n) (l n) (fun φ => Complex.exp ((adsField (a n) (N n) f φ : ℝ) * Complex.I))
      - (Real.exp (-(∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) f y * Gb α (N n) (l n) x y) / 2) : ℂ)) atTop (𝓝 0) := by
  classical
  obtain ⟨K, M, K1, M0, hK⟩ := supp_bulk hf
  obtain ⟨c, δ, c0, δ0, H⟩ := box_est hα hg K1
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (ev_good h l0 hl δ0)
  have G : ∀ n, n0 ≤ n → ∀ M' : ℝ, 0 ≤ M' → ∀ u : half (N n) → ℝ, (∀ x, |u x| ≤ M' * |ws (a n) f x|) → (∀ x, 0 ≤ u x) →
      av α (N n) (l n) (fun φ => ls u φ ^ 2) ≤ c * (M' * M) ^ 2 ∧
      |3 * av α (N n) (l n) (fun φ => ls u φ ^ 2) ^ 2 - av α (N n) (l n) fun φ => ls u φ ^ 4| ≤ c * (2 * (l n * N n)) * (M' * M) ^ 4 := fun n hn M' M0' u hu u0 => by
    obtain ⟨a1, h1, -, h3⟩ := hn0 n hn
    have a0 := h.1 n
    set X := (half (N n)).filter fun x => f (pt (a n) x) ≠ 0
    have B : Bulk X (sc (a n)) K := ⟨fun x hx => (hK _ a0 a1 x (Finset.mem_filter.1 hx).2).1, fun x hx => (hK _ a0 a1 x (Finset.mem_filter.1 hx).2).2.1⟩
    have i0 : 0 ≤ ((sc (a n) : ℝ) ^ 3)⁻¹ := by positivity
    have u1 : ∀ x : half (N n), |u x| ≤ if (x : Site) ∈ X then (M' * M) * ((sc (a n) : ℝ) ^ 3)⁻¹ else 0 := fun x => by
      refine (hu x).trans ?_
      by_cases k : f (pt (a n) x) = 0
      · have : ws (a n) f x = 0 := by unfold ws; rw [k]; ring
        rw [this, abs_zero, mul_zero]; split_ifs <;> positivity
      · rw [ite_eq_left (Finset.mem_filter.2 ⟨x.2, k⟩), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK _ a0 a1 x k).2.2 M0'
    obtain ⟨-, r1, r2⟩ := H (N n) (sc (a n)) (l n) (l0 n) h1 (sc_le a0 a1).1 X (Finset.filter_subset _ _) B (M' * M) (by positivity) u u u1 u1
    exact ⟨r1, (r2 u0).trans (by gcongr)⟩
  rw [← tendsto_add_atTop_iff_nat n0]
  set w : ∀ n, half (N (n + n0)) → ℝ := fun n x => max (ws (a (n + n0)) f x) 0 with hw
  set v : ∀ n, half (N (n + n0)) → ℝ := fun n x => max (-ws (a (n + n0)) f x) 0 with hv
  have w0 : ∀ n x, 0 ≤ w n x := fun n x => le_max_right _ _
  have v0 : ∀ n x, 0 ≤ v n x := fun n x => le_max_right _ _
  have wb : ∀ n x, w n x ≤ |ws (a (n + n0)) f x| := fun n x => max_le (le_abs_self _) (abs_nonneg _)
  have vb : ∀ n x, v n x ≤ |ws (a (n + n0)) f x| := fun n x => max_le (neg_le_abs _) (abs_nonneg _)
  have wv : ∀ n x, w n x - v n x = ws (a (n + n0)) f x := fun n x => by
    simp only [hw, hv]; rcases le_total 0 (ws (a (n + n0)) f x) with k | k
    · rw [max_eq_left k, max_eq_right (by linarith)]; ring
    · rw [max_eq_right k, max_eq_left (by linarith)]; ring
  have F := fin_gauss (ι := fun n => half (N (n + n0))) (lam := fun n _ => 4 * l (n + n0)) (b := fun n x => siteW α x - 12 * l (n + n0) * greenC α (N (n + n0)) x x) (J := fun n => adj (N (n + n0)))
    (fun n _ => by have := l0 (n + n0); positivity) (fun n => adj_nn _) (fun n => adj_symm _) w0 v0 (K := c * (1 * M) ^ 2)
    (fun n => (G (n + n0) (by omega) 1 one_pos.le (w n) (fun x => by rw [abs_of_nonneg (w0 n x), one_mul]; exact wb n x) (w0 n)).1)
    (fun n => (G (n + n0) (by omega) 1 one_pos.le (v n) (fun x => by rw [abs_of_nonneg (v0 n x), one_mul]; exact vb n x) (v0 n)).1)
    (fun p q p0 q0 => by
      have lim : Tendsto (fun n => c * (2 * (l (n + n0) * N (n + n0))) * ((p + q) * M) ^ 4) atTop (𝓝 0) := by
        have := (((hl.comp (tendsto_add_atTop_nat n0)).const_mul 2).const_mul c).mul_const (((p + q) * M) ^ 4); simpa using this
      refine squeeze_zero_norm (fun n => ?_) lim
      rw [Real.norm_eq_abs]
      have pos : ∀ x, 0 ≤ p * w n x + q * v n x := fun x => add_nonneg (mul_nonneg p0 (w0 n x)) (mul_nonneg q0 (v0 n x))
      refine (G (n + n0) (by omega) (p + q) (add_nonneg p0 q0) _ (fun x => ?_) pos).2
      rw [abs_of_nonneg (pos x), add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (wb n x) p0) (mul_le_mul_of_nonneg_left (vb n x) q0)) 1
  refine F.congr fun n => ?_
  have l1 := l0 (n + n0)
  rw [weakE_gib _ _ l1]
  simp only [wv, one_mul, ads_ls]
  congr 4
  have s : avg (fun _ => 4 * l (n + n0)) (fun x : half (N (n + n0)) => siteW α x - 12 * l (n + n0) * greenC α (N (n + n0)) x x) (adj (N (n + n0))) (fun φ => ls (fun x : half (N (n + n0)) => ws (a (n + n0)) f x) φ ^ 2)
      = ∑ x : half (N (n + n0)), ∑ y : half (N (n + n0)), ws (a (n + n0)) f x * ws (a (n + n0)) f y * Gb α (N (n + n0)) (l (n + n0)) x y := by
    rw [← av_two l1]; simp only [sq]
  rw [s]; ring

/-- The two-point functions of the smeared fields converge. -/
lemma two_lim {α : ℝ} (hα : -1 / 2 < α) {g : ℝ → ℝ} (hg : GreenBound α) (hG : GreenLimit α g) {a : ℕ → ℝ} {N : ℕ → ℕ} (h : Boxes a N) {l : ℕ → ℝ} (l0 : ∀ n, 0 < l n)
    (hl : Tendsto (fun n => l n * N n) atTop (𝓝 0)) {f f' : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (hf' : Inside f') :
    Tendsto (fun n => weakE α (N n) (l n) fun φ => adsField (a n) (N n) f φ * adsField (a n) (N n) f' φ) atTop (𝓝 (∫ z, dens g f f' z : ℝ)) := by
  have V1 := hG.2 a N h f f' hf hf'
  have V : Tendsto (fun n => ∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) f' y * Gb α (N n) (l n) x y) atTop (𝓝 (∫ z, dens g f f' z)) := by
    have := (cov_lim hα hg h l0 hl hf hf').add V1
    rw [zero_add] at this
    exact this.congr fun n => sub_add_cancel _ _
  have e : ∀ n, weakE α (N n) (l n) (fun φ => adsField (a n) (N n) f φ * adsField (a n) (N n) f' φ)
      = ((∑ x : half (N n), ∑ y : half (N n), ws (a n) f x * ws (a n) f' y * Gb α (N n) (l n) x y : ℝ) : ℂ) := fun n => by
    have q : av α (N n) (l n) (fun φ => ls (fun x : half (N n) => ws (a n) f x) φ * ls (fun x : half (N n) => ws (a n) f' x) φ)
        = ∫ φ, ls (fun x : half (N n) => ws (a n) f x) φ * ls (fun x : half (N n) => ws (a n) f' x) φ ∂(gib (fun _ => 4 * l n) (fun x : half (N n) => siteW α x - 12 * l n * greenC α (N n) x x) (adj (N n))) :=
      (gib_avg (fun _ => by have := l0 n; positivity) _).symm
    rw [weakE_gib _ _ (l0 n), ← av_two (l0 n), q, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun φ => by dsimp only; rw [ads_ls, ads_ls, Complex.ofReal_mul])
  simp only [e]
  exact (Complex.continuous_ofReal.tendsto _).comp V

/-- **The Theorem of `ads_weak_window.md`, given its two lemmas on the free lattice model.** -/
theorem weak_free {α : ℝ} (hα : -1 / 2 < α) {g : ℝ → ℝ} (hg : GreenBound α) (hG : GreenLimit α g) : WeakFree α g := by
  refine ⟨hG.1, fun a N h l l0 hl => ⟨fun k f hf c => ?_, fun f f' hf hf' => ?_⟩⟩
  · set F : (Fin 4 → ℝ) → ℝ := fun y => ∑ i, c i * f i y with hF
    have iF : Inside F := by
      refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).1, ?_, ?_⟩
      · exact HasCompactSupport.intro (isCompact_iUnion fun i => (hf i).2.1.isCompact) fun x hx => Finset.sum_eq_zero fun i _ => by
          rw [image_eq_zero_of_notMem_tsupport fun k => hx (Set.mem_iUnion.2 ⟨i, k⟩), mul_zero]
      · have cl : IsClosed (⋃ i, tsupport (f i)) := isClosed_iUnion_of_finite fun i => isClosed_tsupport _
        refine (closure_minimal (fun x hx => ?_) cl).trans (Set.iUnion_subset fun i => (hf i).2.2)
        by_contra k
        exact hx (Finset.sum_eq_zero fun i _ => by rw [image_eq_zero_of_notMem_tsupport fun j => k (Set.mem_iUnion.2 ⟨i, j⟩), mul_zero])
    have wF : ∀ n (x : Site), ws (a n) F x = ∑ i, c i * ws (a n) (f i) x := fun n x => by
      unfold ws; simp only [hF, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have aF : ∀ n (φ : half (N n) → ℝ), adsField (a n) (N n) F φ = ∑ i, c i * adsField (a n) (N n) (f i) φ := fun n φ => by
      simp only [ads_ls, ls, wF, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
    have V : Tendsto (fun n => ∑ x : half (N n), ∑ y : half (N n), ws (a n) F x * ws (a n) F y * greenC α (N n) x y) atTop (𝓝 (∑ i, ∑ j, c i * c j * ∫ z, dens g (f i) (f j) z)) := by
      refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hG.2 a N h (f i) (f j) (hf i) (hf j)).const_mul (c i * c j)).congr fun n => ?_
      simp only [wF, Finset.sum_mul, Finset.mul_sum]
      calc _ = ∑ i, ∑ x : half (N n), ∑ y : half (N n), ∑ j, c i * c j * (ws (a n) (f i) x * ws (a n) (f j) y * greenC α (N n) x y) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ x : half (N n), ∑ y : half (N n), ∑ i, ∑ j, c i * c j * (ws (a n) (f i) x * ws (a n) (f j) y * greenC α (N n) x y) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have V2 := (cov_lim hα hg h l0 hl iF iF).add V
    simp only [sub_add_cancel, zero_add] at V2
    have E : Tendsto (fun n => (Real.exp (-(∑ x : half (N n), ∑ y : half (N n), ws (a n) F x * ws (a n) F y * Gb α (N n) (l n) x y) / 2) : ℂ)) atTop
        (𝓝 (Real.exp (-(∑ i, ∑ j, c i * c j * ∫ z, dens g (f i) (f j) z) / 2) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (V2.neg.div_const 2))
    have R := (one_gauss hα hg h l0 hl iF).add E
    simp only [sub_add_cancel, zero_add] at R
    refine R.congr fun n => ?_
    exact congrArg (weakE α (N n) (l n)) (funext fun φ => by rw [aF, mul_comm])
  · exact two_lim hα hg hG h l0 hl hf hf'

end FlatTriviality
