import FixedCoupling.RgLsB3
/-!
Package S4b (second half), part 4, **the reproducing formula** (used instead of the discrete Fourier series of Lemma 12):
`φ(x) = ∑_β ∑_y S^|β| D^βφ(y) E_β(y,x)`, `|β| ≤ P+5`, `S^|α| |D^α E_β(y,·)| ≤ C S⁻⁴` for `|α| ≤ P`, `E_β(y,x) = 0` for `|x-y| > C S`.
And smooth cut-off functions.
-/
open Finset
namespace Rg
variable {M : ℕ} [NeZero M]

lemma lsB_op_single (a : cov_Alg (norm_Site 4 M)) (φ : norm_Site 4 M → ℝ) (x) : lsB_Op a φ x = ∑ y, φ y * lsB_Op a (Pi.single y 1) x := by
  classical
  have h : φ = ∑ y, φ y • (Pi.single y (1:ℝ) : norm_Site 4 M → ℝ) := by ext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h, map_sum, Finset.sum_apply]
  exact sum_congr rfl fun y _ => by rw [map_smul]; rfl

lemma lsB_ker_zero {a : cov_Alg (norm_Site 4 M)} {R : ℝ} (h : lsB_Lo a R) {x y : norm_Site 4 M} (hxy : R < cov_len (y - x)) :
    lsB_Op a (Pi.single y 1) x = 0 := by
  refine h.2 _ x fun z hz => ?_
  rw [Pi.single_apply, ite_eq_right]
  rintro rfl; exact absurd hz (not_le.2 hxy)

lemma lsB_ker_D {a : cov_Alg (norm_Site 4 M)} {B : ℝ} (v : List (Fin 4 × Bool)) (h : lsB_Sm (lsB_dl v * a) B) (x y : norm_Site 4 M) :
    |mom_D v (fun x => lsB_Op a (Pi.single y 1) x) x| ≤ B := by
  have h1 := h.2 (Pi.single y 1) x
  rw [lsB_op_mul, lsB_dl_op] at h1
  refine h1.trans (le_of_eq ?_)
  rw [sum_eq_single y (fun z _ hz => by simp [Pi.single_apply, hz]) (by simp)]; simp

lemma lsB_geo {L : ℕ} (hL : 2 ≤ L) (I : ℕ) : ∑ i ∈ range I, (L:ℝ) ^ (i + 1) ≤ 2 * L ^ I := by
  have L2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  induction I with
  | zero => simp
  | succ I ih =>
    rw [sum_range_succ]
    have : (0:ℝ) < L ^ I := by positivity
    rw [pow_succ]; nlinarith

/-- The words. -/
abbrev lsB_Di (P : ℕ) := Σ n : Fin (P + 7), Fin n → Fin 4 × Bool

open Classical in
theorem lsB_rep (P : ℕ) {L : ℕ} (hL : 2 ≤ L) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (I : ℕ), L ^ I ≤ M →
    ∃ E : lsB_Di P → norm_Site 4 M → norm_Site 4 M → ℝ,
      (∀ (φ : norm_Site 4 M → ℝ) x, φ x = ∑ β, ∑ y, (((L:ℝ) ^ I) ^ (β.1 : ℕ) * norm_diffs β.2 φ y) * E β y x) ∧
      (∀ β y (v : List (Fin 4 × Bool)), v.length ≤ P → ∀ x, ((L:ℝ) ^ I) ^ v.length * |mom_D v (E β y) x| ≤ C * (((L:ℝ) ^ I) ^ 4)⁻¹) ∧
      ∀ β y x, C * (L:ℝ) ^ I < cov_len (y - x) → E β y x = 0 := by
  set m := P + 5 with hm
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  set C1 : ℝ := 2 * (2 * L) ^ (P + 4) * ((m + 1) * (4 * (P + 1)) ^ m) with hC1
  set C0 : ℝ := (m + 1) * 2 ^ m * 2 ^ P with hC0
  set CR : ℝ := (m + 1) * (4 * (P + 1)) with hCR
  have c1 : 0 ≤ C1 := by positivity
  have c0 : 0 ≤ C0 := by positivity
  have cr : 0 ≤ CR := by positivity
  refine ⟨1 + CR + C0 + 4 ^ m * (2 * C1), by nlinarith [show (0:ℝ) ≤ 4 ^ m * (2 * C1) by positivity], fun M _ I hI => ?_⟩
  have hiI : ∀ i < I, L ^ (i + 1) ≤ M := fun i hi => (Nat.pow_le_pow_right (by omega) hi).trans hI
  have hst : ∀ i : ℕ, ∃ T : (Fin m → Fin 4) → cov_Alg (norm_Site 4 M), i < I →
      lsB_B (M := M) (L ^ i) (P + 1) m - lsB_B (L ^ (i + 1)) (P + 1) m = ∑ w, lsB_dl (lsB_wd w) * T w ∧
      ∀ w, lsB_Lo (T w) (CR * (L:ℝ) ^ I) ∧ ∀ v : List (Fin 4 × Bool), v.length ≤ P →
        lsB_Sm (lsB_dl v * T w) (C1 * ((L:ℝ) ^ I) ^ m * (((L:ℝ) ^ I) ^ (v.length + 4))⁻¹ * ((L:ℝ) ^ (i + 1) / L ^ I)) := fun i => by
    by_cases hi : i < I
    · obtain ⟨T, h1, h2⟩ := lsB_step (M := M) P m (L := L) (by omega) (l := L ^ i) (Nat.one_le_pow _ _ (by omega)) (by rw [← pow_succ']; exact hiI i hi)
      rw [← pow_succ'] at h1 h2
      refine ⟨T, fun _ => ⟨h1, fun w => ⟨(h2 w).1.mono ?_, fun v hv => ((h2 w).2 v hv).mono ?_⟩⟩⟩
      · rw [← hCR]; push_cast; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ L1 hi) cr
      · rw [← hC1, mul_assoc C1, mul_assoc C1]
        refine mul_le_mul_of_nonneg_left ?_ c1
        push_cast
        set S : ℝ := (L:ℝ) ^ I
        set s : ℝ := (L:ℝ) ^ (i + 1)
        have s0 : 0 < s := by positivity
        have S0 : 0 < S := by positivity
        have hsS : s ≤ S := pow_le_pow_right₀ L1 hi
        obtain ⟨k, hk⟩ : ∃ k, m = v.length + 4 + (k + 1) := ⟨P - v.length, by omega⟩
        have e : ∀ x : ℝ, 0 < x → x ^ m * (x ^ (v.length + 4))⁻¹ = x ^ (k + 1) := fun x hx => by
          rw [hk, pow_add]; field_simp
        rw [e s s0, e S S0, pow_succ, pow_succ, mul_assoc, mul_div_cancel₀ _ S0.ne']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0.le hsS _) s0.le
    · exact ⟨0, fun h => absurd h hi⟩
  choose T hT using hst
  set S : ℝ := (L:ℝ) ^ I with hS
  have S0 : 0 < S := by positivity
  have S1 : 1 ≤ S := one_le_pow₀ L1
  set T' : (Fin m → Fin 4) → cov_Alg (norm_Site 4 M) := fun w => ∑ i ∈ range I, T i w with hT'
  have hTL : ∀ w, lsB_Lo (T' w) (CR * S) := fun w => lsB_Lo_sum _ (by positivity) fun i hi => ((hT i (mem_range.1 hi)).2 w).1
  have hTS : ∀ w (v : List (Fin 4 × Bool)), v.length ≤ P → lsB_Sm (lsB_dl v * T' w) (S ^ m * (S ^ (v.length + 4))⁻¹ * (2 * C1)) := fun w v hv => by
    rw [hT', mul_sum]
    refine (lsB_Sm_sum _ fun i hi => ((hT i (mem_range.1 hi)).2 w).2 v hv).mono ?_
    rw [← mul_sum, ← sum_div]
    have h1 : (∑ i ∈ range I, (L:ℝ) ^ (i + 1)) / S ≤ 2 := by rw [div_le_iff₀ S0]; exact lsB_geo hL I
    calc _ ≤ C1 * S ^ m * (S ^ (v.length + 4))⁻¹ * 2 := by gcongr
      _ = _ := by ring
  obtain ⟨hBL, hBS⟩ := lsB_last (M := M) P m (l := L ^ I) (Nat.one_le_pow _ _ (by omega)) hI
  rw [← hCR, show ((L ^ I : ℕ) : ℝ) = S by rw [hS]; push_cast; rfl] at hBL
  simp only [← hC0, show ((L ^ I : ℕ) : ℝ) = S by rw [hS]; push_cast; rfl] at hBS
  set B := lsB_B (M := M) (L ^ I) (P + 1) m
  have hone : (1 : cov_Alg (norm_Site 4 M)) = B + ∑ w, lsB_dl (lsB_wd w) * T' w := by
    have h1 : ∑ i ∈ range I, (lsB_B (M := M) (L ^ i) (P + 1) m - lsB_B (L ^ (i + 1)) (P + 1) m) = 1 - B := by
      rw [sum_range_sub' fun i => lsB_B (M := M) (L ^ i) (P + 1) m, pow_zero, lsB_B_one]
    rw [sum_congr rfl fun i hi => (hT i (mem_range.1 hi)).1, sum_comm] at h1
    simp only [hT', mul_sum]; rw [h1]; ring
  let β0 : lsB_Di P := ⟨⟨0, by omega⟩, Fin.elim0⟩
  let βw : (Fin m → Fin 4) → lsB_Di P := fun w => ⟨⟨m, by omega⟩, fun j => (w j, true)⟩
  set E : lsB_Di P → norm_Site 4 M → norm_Site 4 M → ℝ := fun β y x => (if β = β0 then lsB_Op B (Pi.single y 1) x else 0) +
    ∑ w, if β = βw w then (S ^ m)⁻¹ * lsB_Op (T' w) (Pi.single y 1) x else 0 with hE
  refine ⟨E, fun φ x => ?_, fun β y v hv x => ?_, fun β y x hxy => ?_⟩
  · have h1 : φ x = lsB_Op B φ x + ∑ w, lsB_Op (T' w) (mom_D (lsB_wd w) φ) x := by
      have : φ x = lsB_Op (1 : cov_Alg (norm_Site 4 M)) φ x := by rw [map_one]; rfl
      rw [this, hone, map_add, map_sum, LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply, Finset.sum_apply]
      congr 1
      exact sum_congr rfl fun w _ => by rw [mul_comm, lsB_op_mul, lsB_dl_op]
    rw [h1]
    have h2 : ∀ β, ∑ y, (S ^ (β.1 : ℕ) * norm_diffs β.2 φ y) * E β y x = (if β = β0 then ∑ y, (S ^ (β.1 : ℕ) * norm_diffs β.2 φ y) * lsB_Op B (Pi.single y 1) x else 0) +
        ∑ w, if β = βw w then ∑ y, (S ^ (β.1 : ℕ) * norm_diffs β.2 φ y) * ((S ^ m)⁻¹ * lsB_Op (T' w) (Pi.single y 1) x) else 0 := fun β => by
      simp only [hE, mul_add, sum_add_distrib, mul_ite, mul_zero, mul_sum]
      congr 1
      · split_ifs <;> simp
      · rw [sum_comm]; refine sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
    rw [sum_congr rfl fun β _ => h2 β, sum_add_distrib, sum_comm (s := univ) (t := univ)]
    simp only [sum_ite_eq', mem_univ, ite_true]
    congr 1
    · rw [lsB_op_single]; refine sum_congr rfl fun y _ => ?_
      simp only [β0, pow_zero, one_mul]; rfl
    · refine sum_congr rfl fun w _ => ?_
      rw [lsB_op_single]; refine sum_congr rfl fun y _ => ?_
      simp only [βw]
      rw [mom_diffs_eq, ← lsB_wd]; field_simp
  · have e : mom_D v (E β y) x = (if β = β0 then mom_D v (fun x => lsB_Op B (Pi.single y 1) x) x else 0) +
        ∑ w, if β = βw w then (S ^ m)⁻¹ * mom_D v (fun x => lsB_Op (T' w) (Pi.single y 1) x) x else 0 := by
      have e1 : E β y = (if β = β0 then (fun x => lsB_Op B (Pi.single y 1) x) else 0) +
          ∑ w, if β = βw w then (S ^ m)⁻¹ • (fun x => lsB_Op (T' w) (Pi.single y 1) x) else 0 := by
        funext x; simp only [hE, Pi.add_apply, Finset.sum_apply]
        congr 1
        · split_ifs <;> rfl
        · refine sum_congr rfl fun w _ => ?_
          split_ifs <;> rfl
      rw [e1, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
      congr 1
      · split_ifs
        · rfl
        · rw [map_zero]; rfl
      · refine sum_congr rfl fun w _ => ?_
        split_ifs
        · rw [map_smul]; rfl
        · rw [map_zero]; rfl
    have b0 : |if β = β0 then mom_D v (fun x => lsB_Op B (Pi.single y 1) x) x else 0| ≤ C0 * (S ^ (v.length + 4))⁻¹ := by
      split_ifs
      · exact lsB_ker_D v (hBS v hv) x y
      · rw [abs_zero]; positivity
    have b1 : |∑ w, if β = βw w then (S ^ m)⁻¹ * mom_D v (fun x => lsB_Op (T' w) (Pi.single y 1) x) x else 0| ≤ 4 ^ m * (2 * C1) * (S ^ (v.length + 4))⁻¹ := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2 * C1 * (S ^ (v.length + 4))⁻¹) fun w _ => ?_).trans (le_of_eq ?_))
      · split_ifs
        · rw [abs_mul, abs_of_pos (by positivity)]
          refine (mul_le_mul_of_nonneg_left (lsB_ker_D v (hTS w v hv) x y) (by positivity)).trans (le_of_eq ?_)
          field_simp
        · rw [abs_zero]; positivity
      · rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have b2 := (abs_add_le _ _).trans (add_le_add b0 b1)
    rw [← e] at b2
    refine (mul_le_mul_of_nonneg_left b2 (by positivity)).trans ?_
    have e3 : S ^ v.length * (C0 * (S ^ (v.length + 4))⁻¹ + 4 ^ m * (2 * C1) * (S ^ (v.length + 4))⁻¹) = (C0 + 4 ^ m * (2 * C1)) * (S ^ 4)⁻¹ := by
      rw [pow_add]; field_simp
    rw [e3]; gcongr; linarith
  · have h1 : CR * S < cov_len (y - x) := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith [show (0:ℝ) ≤ 4 ^ m * (2 * C1) by positivity]) S0.le) hxy
    simp only [hE]
    rw [lsB_ker_zero hBL h1, sum_eq_zero fun w _ => by rw [lsB_ker_zero (hTL w) h1, mul_zero, ite_self], ite_self, add_zero]

/-- **A smooth cut-off**: `1` where the ball of radius `4PS` lies in `Y`, `0` where it does not meet `Y`. -/
theorem lsB_cutoff (P : ℕ) {l : ℕ} (hl : 1 ≤ l) (Y : Set (norm_Site 4 M)) : ∃ η : norm_Site 4 M → ℝ,
    (∀ x, (∀ y, (cov_len (y - x) : ℝ) ≤ 4 * P * l → y ∈ Y) → η x = 1) ∧ (∀ x, (∀ y, (cov_len (y - x) : ℝ) ≤ 4 * P * l → y ∉ Y) → η x = 0) ∧
    ∀ v : List (Fin 4 × Bool), v.length ≤ P → ∀ x, (l:ℝ) ^ v.length * |mom_D v η x| ≤ 2 ^ P := by
  classical
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have V := lsB_A_V (M := M) hl P
  have hd := fun (v : List (Fin 4 × Bool)) hv => lsB_A_d (M := M) hl (P := P) v hv
  set A := lsB_A (M := M) l P
  let f : norm_Site 4 M → ℝ := fun y => if y ∈ Y then 1 else 0
  refine ⟨lsB_Op A f, fun x hx => ?_, fun x hx => ?_, fun v hv x => ?_⟩
  · have h1 : ∀ x, lsB_Op A (fun _ => (1:ℝ)) x = 1 := fun x => by
      obtain ⟨R, h1, _⟩ := V.2.2
      have h2 : lsB_Op (1 - A) (fun _ => (1:ℝ)) = 0 := by
        rw [h1, map_sum, LinearMap.sum_apply]
        refine sum_eq_zero fun μ _ => ?_
        rw [mul_comm, lsB_op_mul, lsB_d_op]
        have : norm_diff (μ, true) (fun _ : norm_Site 4 M => (1:ℝ)) = 0 := by funext x; simp [mom_diff_apply]
        rw [this, map_zero]
      rw [map_sub, map_one] at h2
      have := congrFun h2 x
      exact (sub_eq_zero.1 this).symm
    have h2 := V.2.1.2 (f - fun _ => 1) x fun y hy => by
      have := hx y hy
      simp [f, this]
    rw [map_sub, Pi.sub_apply, h1] at h2; linarith
  · exact V.2.1.2 f x fun y hy => by simp [f, hx y hy]
  · have h1 := (hd v hv).2 f 1 zero_le_one (fun y => by simp only [f]; split_ifs <;> simp) x
    rw [lsB_op_mul, lsB_dl_op, mul_one] at h1
    calc _ ≤ (l:ℝ) ^ v.length * (2 / l) ^ v.length := by gcongr
      _ = 2 ^ v.length := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
end Rg
