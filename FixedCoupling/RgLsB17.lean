import FixedCoupling.RgLsB15
import FixedCoupling.RgLsB16
/-!
Package S4b (second half), part 17: `lsB_Rp` for `∑_x ∑_y F_C[V_x;V_y]`, from the bounds of the coefficients in `lsB_Sc` (**Lemma 14** in the form used).
-/
open Finset MeasureTheory
open scoped NNReal
namespace Rg

/-- The bounds of the coefficients. `z` is either of the two places. -/
structure lsB_Sc {M : ℕ} [NeZero M] {ι : Type*} (S u R K : ℝ) (lam : ℕ → ℝ) (ω0 : norm_Site 4 M → ℝ) (U4 : norm_Site 4 M → ℝ) (q : ι → norm_Site 4 M → ℝ)
    (a b : ι → List (Fin 4 × Bool)) : Prop where
  a6 : ∀ x y, (cov_len (y - x) : ℝ) ≤ R * S → ∀ z, z = x ∨ z = y → |U4 x * U4 y| * lam 2 * u ^ 4 ≤ K * (S ^ 4 * ω0 z)
  a4 : ∀ x y, (cov_len (y - x) : ℝ) ≤ R * S → ∀ z, z = x ∨ z = y → |U4 x * U4 y| * lam 4 * u ^ 2 ≤ K * (S ^ 2 * ω0 z)
  a2 : ∀ x y, (cov_len (y - x) : ℝ) ≤ R * S → ∀ z, z = x ∨ z = y → |U4 x * U4 y| * lam 6 ≤ K * ω0 z
  b4 : ∀ τ x y, (cov_len (y - x) : ℝ) ≤ R * S → ∀ z, z = x ∨ z = y → ∀ X, (X = U4 x * q τ y ∨ X = U4 y * q τ x) →
    |X| * lam ((a τ).length + 2) * u ^ 2 ≤ K * (S ^ 2 * S ^ (b τ).length * ω0 z) ∧ |X| * lam ((b τ).length + 2) * u ^ 2 ≤ K * (S ^ 2 * S ^ (a τ).length * ω0 z) ∧
    |X| * lam ((a τ).length + 2 + ((b τ).length + 2)) ≤ K * ω0 z
  b2 : ∀ τ τ' x y, (cov_len (y - x) : ℝ) ≤ R * S → ∀ z, z = x ∨ z = y →
    |q τ x * q τ' y| * lam ((a τ).length + (a τ').length + 2) ≤ K * (S ^ ((b τ).length + (b τ').length) * ω0 z) ∧
    |q τ x * q τ' y| * lam ((a τ).length + (b τ').length + 2) ≤ K * (S ^ ((b τ).length + (a τ').length) * ω0 z) ∧
    |q τ x * q τ' y| * lam ((b τ).length + (a τ').length + 2) ≤ K * (S ^ ((a τ).length + (b τ').length) * ω0 z) ∧
    |q τ x * q τ' y| * lam ((b τ).length + (b τ').length + 2) ≤ K * (S ^ ((a τ).length + (a τ').length) * ω0 z)

lemma lsB_96 {c X l K Y : ℝ} (hc : |c| ≤ 96) (hl : 0 ≤ l) (h : |X| * l ≤ K * Y) : |c * X| * l ≤ 96 * K * Y := by
  rw [abs_mul, mul_assoc, mul_assoc 96]
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg (abs_nonneg _) hl)).trans (mul_le_mul_of_nonneg_left h (by norm_num))

lemma lsB_96m {c X l m K Y : ℝ} (hc : |c| ≤ 96) (hl : 0 ≤ l) (hm : 0 ≤ m) (h : |X| * l * m ≤ K * Y) : |c * X| * l * m ≤ 96 * K * Y := by
  rw [mul_assoc] at h ⊢; exact lsB_96 hc (mul_nonneg hl hm) h
lemma lsB_ex {P : ℕ} {S : ℝ} {M : ℕ} [NeZero M] {ω0 : norm_Site 4 M → ℝ} {A A' : ℝ} {U : Set (norm_Site 4 M → ℝ)} {Q Q' : (norm_Site 4 M → ℝ) → ℝ} {k}
    (h : lsB_Rp P S ω0 A U Q k) (e : A = A') (e' : ∀ φ, Q' φ = Q φ) : ∃ k, lsB_Rp P S ω0 A' U Q' k := by
  subst e; rw [show Q' = Q from funext e']; exact ⟨k, h⟩

lemma lsB_pr1 (f : Fin (0 + 1) → ℝ) : ∏ i, f i = f 0 := Fin.prod_univ_one f
lemma lsB_pr2 (f : Fin (1 + 1) → ℝ) : ∏ i, f i = f 0 * f 1 := Fin.prod_univ_two f
lemma lsB_pr3 (f : Fin (2 + 1) → ℝ) : ∏ i, f i = f 0 * f 1 * f 2 := Fin.prod_univ_three f
lemma lsB_cm3 {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → κ → κ → ℝ) : ∑ l, ∑ a, ∑ b, T l a b = ∑ a, ∑ b, ∑ l, T l a b := lsB_comm3 T

set_option maxHeartbeats 2000000 in
theorem lsB_FCRp {ι : Type*} [Fintype ι] {P L N : ℕ} [NeZero L] {S u : ℝ} {ω0 : norm_Site 4 (L ^ N) → ℝ} {U : Set (norm_Site 4 (L ^ N) → ℝ)} {Γ : st_Cov L N} {Cg R : ℝ} {lam : ℕ → ℝ} (G : lsB_Gd Γ S Cg R lam)
    (ω00 : ∀ x, 0 ≤ ω0 x) (hS : 0 < S) (hu : 1 ≤ u) (Cg0 : 1 ≤ Cg) (hP : 2 ≤ P)
    (hU : ∀ χ ∈ U, ∀ n ≤ P, ∀ (w : Fin n → Fin 4 × Bool) x, S ^ n * |norm_diffs w χ x| ≤ u / S) {K : ℝ} (K0 : 0 ≤ K)
    {U4 : norm_Site 4 (L ^ N) → ℝ} {q : ι → norm_Site 4 (L ^ N) → ℝ} {a b : ι → List (Fin 4 × Bool)} (ha : ∀ τ, (a τ).length ≤ 2) (hb : ∀ τ, (b τ).length ≤ 2)
    (hC : ∀ x y, Γ y x = Γ x y) (H : lsB_Sc S u R K lam ω0 U4 q a b) :
    ∃ k, lsB_Rp P S ω0 ((4 + 6 * Fintype.card ι + 4 * Fintype.card ι ^ 2) * (5000 * Real.exp (|R| / 100) * (96 * K * Cg ^ 3))) U
      (fun φ => (∑ x, ∑ y, st_FC Γ (lsB_Vs (U4 x) (fun τ => q τ x) a b x) (lsB_Vs (U4 y) (fun τ => q τ y) a b y) φ).re) k := by
  classical
  set A := 5000 * Real.exp (|R| / 100) * (96 * K * Cg ^ 3) with hA
  have A0 : 0 ≤ A := by positivity
  have K1 : 0 ≤ 96 * K := by positivity
  have l0 := fun e => (G.l0 e).le
  have u2 : 0 ≤ u ^ 2 := by positivity
  have u4 : 0 ≤ u ^ 4 := by positivity
  have n96 : |(4:ℝ)| ≤ 96 ∧ |(12:ℝ)| ≤ 96 ∧ |(16:ℝ)| ≤ 96 ∧ |(72:ℝ)| ≤ 96 ∧ |(96:ℝ)| ≤ 96 ∧ |(1:ℝ)| ≤ 96 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_of_pos (by norm_num)] <;> norm_num
  obtain ⟨n4, n12, n16, n72, n96, n1⟩ := n96
  -- the quartic parts
  obtain ⟨k1, r1⟩ := lsB_ct6 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 0) (by omega) (fun _ => ([], [])) (by simp) K1 (fun x y => 16 * (U4 x * U4 y))
    (fun x y h z hz => by have := lsB_96m n16 (l0 2) u4 (H.a6 x y h z hz); simpa using this)
  obtain ⟨k2, r2⟩ := lsB_ct4 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 1) (by omega) (fun _ => ([], [])) (by simp) K1 (fun x y => 72 * (U4 x * U4 y)) [] [] (by simp) (by simp) true true false false
    (fun x y h z hz => by have := lsB_96m n72 (l0 4) u2 (H.a4 x y h z hz); simpa using this)
  obtain ⟨k3, r3⟩ := lsB_ct2 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 2) (by omega) (fun _ => ([], [])) (by simp) K1 (fun x y => 96 * (U4 x * U4 y)) [] [] (by simp) (by simp) true false
    (fun x y h z hz => by have := lsB_96 n96 (l0 6) (H.a2 x y h z hz); simpa using this)
  -- one quartic, one quadratic
  have h42 : ∀ τ ∈ (univ : Finset ι), ∃ k, lsB_Rp P S ω0 (A + A + A) U (fun φ => ∑ x, ∑ y, (U4 x * q τ y * (4 * φ x ^ 3 * (mom_DD Γ [] (a τ) x y * mom_D (b τ) φ y + mom_DD Γ [] (b τ) x y * mom_D (a τ) φ y) +
      12 * mom_DD Γ [] (a τ) x y * mom_DD Γ [] (b τ) x y * φ x ^ 2))) k := fun τ _ => by
    have ht := fun x y h z hz => H.b4 τ x y h z hz _ (Or.inl rfl)
    obtain ⟨k1, r1⟩ := lsB_ct4 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 0) (by omega) (fun _ => ([], a τ)) (fun _ => by simpa using (ha τ).trans (by norm_num)) K1 (fun x y => 4 * (U4 x * q τ y)) [] (b τ) (by simp) (hb τ) true true true false
      (fun x y h z hz => by have := lsB_96m n4 (l0 _) u2 ((ht x y h z hz).1); simpa using this)
    obtain ⟨k2, r2⟩ := lsB_ct4 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 0) (by omega) (fun _ => ([], b τ)) (fun _ => by simpa using (hb τ).trans (by norm_num)) K1 (fun x y => 4 * (U4 x * q τ y)) [] (a τ) (by simp) (ha τ) true true true false
      (fun x y h z hz => by have := lsB_96m n4 (l0 _) u2 ((ht x y h z hz).2.1); simpa using this)
    obtain ⟨k3, r3⟩ := lsB_ct2 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 1) (by omega) (![([], a τ), ([], b τ)]) (by have := ha τ; have := hb τ; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp <;> omega) K1 (fun x y => 12 * (U4 x * q τ y)) [] [] (by simp) (by simp) true true
      (fun x y h z hz => by have := lsB_96 n12 (l0 _) (ht x y h z hz).2.2; simpa [Fin.sum_univ_two] using this)
    refine lsB_ex ((r1.add r2).add r3) (by ring) fun φ => ?_
    · beta_reduce
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [lsB_pr1, lsB_pr2, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, Bool.false_eq_true, ite_false, mom_D_nil]
      ring
  have h24 : ∀ τ ∈ (univ : Finset ι), ∃ k, lsB_Rp P S ω0 (A + A + A) U (fun φ => ∑ x, ∑ y, (U4 y * q τ x * (4 * φ y ^ 3 * (mom_DD Γ (a τ) [] x y * mom_D (b τ) φ x + mom_DD Γ (b τ) [] x y * mom_D (a τ) φ x) +
      12 * mom_DD Γ (a τ) [] x y * mom_DD Γ (b τ) [] x y * φ y ^ 2))) k := fun τ _ => by
    have ht := fun x y h z hz => H.b4 τ x y h z hz _ (Or.inr rfl)
    obtain ⟨k1, r1⟩ := lsB_ct4 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 0) (by omega) (fun _ => (a τ, [])) (fun _ => by simpa using (ha τ).trans (by norm_num)) K1 (fun x y => 4 * (U4 y * q τ x)) [] (b τ) (by simp) (hb τ) false false false true
      (fun x y h z hz => by have := lsB_96m n4 (l0 _) u2 ((ht x y h z hz).1); simpa using this)
    obtain ⟨k2, r2⟩ := lsB_ct4 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 0) (by omega) (fun _ => (b τ, [])) (fun _ => by simpa using (hb τ).trans (by norm_num)) K1 (fun x y => 4 * (U4 y * q τ x)) [] (a τ) (by simp) (ha τ) false false false true
      (fun x y h z hz => by have := lsB_96m n4 (l0 _) u2 ((ht x y h z hz).2.1); simpa using this)
    obtain ⟨k3, r3⟩ := lsB_ct2 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 1) (by omega) (![(a τ, []), (b τ, [])]) (by have := ha τ; have := hb τ; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp <;> omega) K1 (fun x y => 12 * (U4 y * q τ x)) [] [] (by simp) (by simp) false false
      (fun x y h z hz => by have := lsB_96 n12 (l0 _) (ht x y h z hz).2.2; simpa [Fin.sum_univ_two] using this)
    refine lsB_ex ((r1.add r2).add r3) (by ring) fun φ => ?_
    · beta_reduce
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [lsB_pr1, lsB_pr2, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, Bool.false_eq_true, ite_false, mom_D_nil]
      ring
  have h22 : ∀ t ∈ (univ : Finset (ι × ι)), ∃ k, lsB_Rp P S ω0 (A + A + A + A) U (fun φ => ∑ x, ∑ y, (q t.1 x * q t.2 y * (mom_DD Γ (a t.1) (a t.2) x y * mom_D (b t.1) φ x * mom_D (b t.2) φ y +
      mom_DD Γ (a t.1) (b t.2) x y * mom_D (b t.1) φ x * mom_D (a t.2) φ y + mom_DD Γ (b t.1) (a t.2) x y * mom_D (a t.1) φ x * mom_D (b t.2) φ y + mom_DD Γ (b t.1) (b t.2) x y * mom_D (a t.1) φ x * mom_D (a t.2) φ y))) k := fun t _ => by
    have ht := fun x y h z hz => H.b2 t.1 t.2 x y h z hz
    have la := ha t.1; have la' := ha t.2; have lb := hb t.1; have lb' := hb t.2
    obtain ⟨k1, r1⟩ := lsB_ct2 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 0) (by omega) (fun _ => (a t.1, a t.2)) (fun _ => by simp only; omega) K1 (fun x y => 1 * (q t.1 x * q t.2 y)) (b t.1) (b t.2) lb lb' true false
      (fun x y h z hz => by have := lsB_96 n1 (l0 _) (ht x y h z hz).1; simpa using this)
    obtain ⟨k2, r2⟩ := lsB_ct2 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 0) (by omega) (fun _ => (a t.1, b t.2)) (fun _ => by simp only; omega) K1 (fun x y => 1 * (q t.1 x * q t.2 y)) (b t.1) (a t.2) lb la' true false
      (fun x y h z hz => by have := lsB_96 n1 (l0 _) (ht x y h z hz).2.1; simpa using this)
    obtain ⟨k3, r3⟩ := lsB_ct2 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 0) (by omega) (fun _ => (b t.1, a t.2)) (fun _ => by simp only; omega) K1 (fun x y => 1 * (q t.1 x * q t.2 y)) (a t.1) (b t.2) la lb' true false
      (fun x y h z hz => by have := lsB_96 n1 (l0 _) (ht x y h z hz).2.2.1; simpa using this)
    obtain ⟨k4, r4⟩ := lsB_ct2 (P := P) (U := U) G ω00 hS hu Cg0 hP hU (n := 0) (by omega) (fun _ => (b t.1, b t.2)) (fun _ => by simp only; omega) K1 (fun x y => 1 * (q t.1 x * q t.2 y)) (a t.1) (a t.2) la la' true false
      (fun x y h z hz => by have := lsB_96 n1 (l0 _) (ht x y h z hz).2.2.2; simpa using this)
    refine lsB_ex (((r1.add r2).add r3).add r4) (by ring) fun φ => ?_
    · beta_reduce
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [lsB_pr1, ite_true, Bool.false_eq_true, ite_false]
      ring
  obtain ⟨k42, r42⟩ := lsB_Rp.sum univ (by positivity) ω00 _ h42
  obtain ⟨k24, r24⟩ := lsB_Rp.sum univ (by positivity) ω00 _ h24
  obtain ⟨k22, r22⟩ := lsB_Rp.sum univ (by positivity) ω00 _ h22
  have r0 := lsB_Rp.const (P := P) (S := S) (U := U) A0 ω00 (∑ x, ∑ y, (U4 x * U4 y * (24 * mom_DD Γ [] [] x y ^ 4) + ∑ τ, ∑ τ', q τ x * q τ' y *
    (mom_DD Γ (a τ) (a τ') x y * mom_DD Γ (b τ) (b τ') x y + mom_DD Γ (a τ) (b τ') x y * mom_DD Γ (b τ) (a τ') x y)))
  refine lsB_ex (((((r1.add r2).add r3).add r42).add r24).add (r22.add r0)) (by simp only [card_univ, Fintype.card_prod]; push_cast; ring) fun φ => ?_
  · · beta_reduce
      have e : ∀ x y, st_FC Γ (lsB_Vs (U4 x) (fun τ => q τ x) a b x) (lsB_Vs (U4 y) (fun τ => q τ y) a b y) φ = _ := fun x y => lsB_Fxy hC U4 q a b x y φ
      simp only [e, ← Complex.ofReal_sum, Complex.ofReal_re]
      rw [lsB_cm3, lsB_cm3, lsB_cm3]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [lsB_pr1, lsB_pr2, lsB_pr3, ite_true, Bool.false_eq_true, ite_false, mom_D_nil, Fintype.sum_prod_type, mul_add, mul_sum, sum_add_distrib]
      ring_nf
end Rg
