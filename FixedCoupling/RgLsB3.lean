import FixedCoupling.RgLsB2
/-!
Package S4b (second half), part 3: products of factors `1 - A` in the form `∑_w D^w T_w`, and one scale of the telescopic sum:
`B_l - B_{l'} = ∑_w D^w T_w`, `B_l = 1 - (1 - A_l)^(m+1)`, with `T_w` smoothing.
-/
open Finset
namespace Rg
variable {M : ℕ} [NeZero M]

/-- The word of positive differences. -/
def lsB_wd {m : ℕ} (w : Fin m → Fin 4) : List (Fin 4 × Bool) := List.ofFn fun j => (w j, true)
/-- `x = ∑_w D^w T_w` over words of length `m`, `‖T_w‖ ≤ N`, range `R`. -/
def lsB_U (m : ℕ) (N R : ℝ) (x : cov_Alg (norm_Site 4 M)) : Prop :=
  ∃ T : (Fin m → Fin 4) → cov_Alg (norm_Site 4 M), x = ∑ w, lsB_dl (lsB_wd w) * T w ∧ ∀ w, lsB_Bd (T w) N ∧ lsB_Lo (T w) R

lemma lsB_U_prod {m : ℕ} {N R : ℝ} {x : Fin m → cov_Alg (norm_Site 4 M)}
    (h : ∀ j, ∃ T : Fin 4 → cov_Alg (norm_Site 4 M), x j = ∑ μ, lsB_d (μ, true) * T μ ∧ ∀ μ, lsB_Bd (T μ) N ∧ lsB_Lo (T μ) R) :
    lsB_U m (N ^ m) (m * R) (∏ j, x j) := by
  choose T h1 h2 using h
  refine ⟨fun w => ∏ j, T j (w j), ?_, fun w => ⟨?_, ?_⟩⟩
  · rw [prod_congr rfl fun j _ => h1 j, prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun w _ => ?_
    rw [prod_mul_distrib, lsB_dl, lsB_wd, List.map_ofFn, List.prod_ofFn]; rfl
  · have := lsB_Bd_prod (univ : Finset (Fin m)) (N := fun _ => N) fun j _ => (h2 j (w j)).1
    simpa using this
  · have := lsB_Lo_prod (univ : Finset (Fin m)) (R := fun _ => R) fun j _ => (h2 j (w j)).2
    simpa using this

lemma lsB_ite_prod {R : Type*} [CommRing R] (x y : R) {m a : ℕ} (h : a ≤ m) : ∏ j : Fin m, (if (j : ℕ) < a then x else y) = x ^ a * y ^ (m - a) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < a then x else y) m, ← prod_range_mul_prod_Ico _ h]
  congr 1
  · rw [prod_congr rfl fun j hj => ite_eq_left (mem_range.1 hj), prod_const, card_range]
  · rw [prod_congr rfl fun j hj => ite_eq_right (not_lt.2 (mem_Ico.1 hj).1), prod_const, Nat.card_Ico]

lemma lsB_U.sum {m : ℕ} {N R : ℝ} (hR : 0 ≤ R) (s : Finset ℕ) {x : ℕ → cov_Alg (norm_Site 4 M)} (h : ∀ a ∈ s, lsB_U m N R (x a)) :
    lsB_U m (s.card * N) R (∑ a ∈ s, x a) := by
  classical
  have h' : ∀ a, ∃ T : (Fin m → Fin 4) → cov_Alg (norm_Site 4 M), a ∈ s → x a = ∑ w, lsB_dl (lsB_wd w) * T w ∧ ∀ w, lsB_Bd (T w) N ∧ lsB_Lo (T w) R := fun a => by
    by_cases ha : a ∈ s
    · obtain ⟨T, hT⟩ := h a ha; exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose T hT using h'
  refine ⟨fun w => ∑ a ∈ s, T a w, ?_, fun w => ⟨?_, ?_⟩⟩
  · simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun a ha => (hT a ha).1
  · have := lsB_Bd_sum s (N := fun _ => N) fun a ha => ((hT a ha).2 w).1
    simpa using this
  · exact lsB_Lo_sum s hR fun a ha => ((hT a ha).2 w).2

/-- `B_l = 1 - (1 - A_l)^(m+1)`. -/
noncomputable def lsB_B (l p m : ℕ) : cov_Alg (norm_Site 4 M) := 1 - (1 - lsB_A l p) ^ (m + 1)
lemma lsB_B_one (p m : ℕ) : lsB_B (M := M) 1 p m = 1 := by
  have h : ∀ μ, lsB_b (M := M) 1 μ = 1 := fun μ => by simp [lsB_b, cov_s_zero]
  simp [lsB_B, lsB_A, h]

lemma lsB_V.Bd1 {l : ℕ} {N : ℝ} {a : cov_Alg (norm_Site 4 M)} (h : lsB_V l N a) : lsB_Bd (1 - a) 2 := (lsB_Bd_one.sub h.1).mono (by norm_num)

/-- One step between the scales `l` and `L l`. -/
theorem lsB_step (P m : ℕ) {L : ℕ} (hL : 1 ≤ L) {l : ℕ} (hl : 1 ≤ l) (hM : L * l ≤ M) :
    ∃ T : (Fin m → Fin 4) → cov_Alg (norm_Site 4 M), lsB_B (M := M) l (P + 1) m - lsB_B (L * l) (P + 1) m = ∑ w, lsB_dl (lsB_wd w) * T w ∧
      ∀ w, lsB_Lo (T w) ((m + 1) * (4 * (P + 1)) * (L * l : ℕ)) ∧ ∀ v : List (Fin 4 × Bool), v.length ≤ P →
        lsB_Sm (lsB_dl v * T w) (2 * (2 * L) ^ (P + 4) * ((m + 1) * (4 * (P + 1)) ^ m) * (((L * l : ℕ) : ℝ) ^ m * (((L * l : ℕ) : ℝ) ^ (v.length + 4))⁻¹)) := by
  set l' := L * l with hl'
  have h1l : l ≤ l' := Nat.le_mul_of_pos_left _ hL
  have hl1 : 1 ≤ l' := hl.trans h1l
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have L0 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have l0' : (0:ℝ) < l' := by exact_mod_cast hl1
  have hll : (l:ℝ) ≤ l' := by exact_mod_cast h1l
  set N : ℝ := 4 * (P + 1) with hN
  have N0 : 0 ≤ N := by positivity
  have V := lsB_A_V (M := M) hl (P + 1)
  have V' := lsB_A_V (M := M) hl1 (P + 1)
  rw [show (4 * ((P + 1 : ℕ) : ℝ)) = N by rw [hN]; push_cast; ring] at V V'
  set A := lsB_A (M := M) l (P + 1)
  set A' := lsB_A (M := M) l' (P + 1)
  have key : ∀ a ∈ range (m + 1), lsB_U (M := M) m ((N * l') ^ m) (m * (N * l')) ((1 - A') ^ a * (1 - A) ^ (m + 1 - 1 - a)) := fun a ha => by
    have ha : a ≤ m := by have := mem_range.1 ha; omega
    rw [Nat.add_sub_cancel, ← lsB_ite_prod _ _ ha]
    refine lsB_U_prod fun j => ?_
    split_ifs
    · exact V'.2.2
    · obtain ⟨R, h1, h2⟩ := V.2.2
      have : N * l ≤ N * l' := mul_le_mul_of_nonneg_left hll N0
      exact ⟨R, h1, fun μ => ⟨(h2 μ).1.mono this, (h2 μ).2.mono this⟩⟩
  obtain ⟨T, hT1, hT2⟩ := lsB_U.sum (by positivity) _ key
  rw [card_range] at hT2
  refine ⟨fun w => (A - A') * T w, ?_, fun w => ⟨?_, fun v hv => ?_⟩⟩
  · have e := (Commute.all (1 - A') (1 - A)).geom_sum₂_mul (m + 1)
    rw [show lsB_B (M := M) l (P + 1) m - lsB_B l' (P + 1) m = (1 - A') ^ (m + 1) - (1 - A) ^ (m + 1) by simp only [lsB_B]; ring, ← e, hT1, sum_mul]
    exact sum_congr rfl fun w _ => by ring
  · have h1 : N * l ≤ N * l' := mul_le_mul_of_nonneg_left hll N0
    refine (((V.2.1.mono h1).sub V'.2.1).mul (hT2 w).2).mono (le_of_eq ?_)
    ring
  · have s1 := lsB_A_Sm (M := M) hl (h1l.trans hM) v hv
    have s2 := lsB_A_Sm (M := M) hl1 hM v hv
    have h2 : ∀ x : ℝ, 0 < x → l' ≤ L * x → (2 / x) ^ v.length * (x ^ 4)⁻¹ ≤ (2 * L) ^ (P + 4) * ((l':ℝ) ^ (v.length + 4))⁻¹ := fun x x0 hx => by
      have a1 : 2 / x ≤ 2 * L / l' := by rw [div_le_div_iff₀ x0 l0']; nlinarith
      have a2 : (x ^ 4)⁻¹ ≤ (2 * L / l') ^ 4 := by
        rw [← inv_pow]; refine pow_le_pow_left₀ (by positivity) ?_ 4
        refine le_trans ?_ a1; rw [inv_eq_one_div]; gcongr; norm_num
      calc _ ≤ (2 * (L:ℝ) / l') ^ v.length * (2 * (L:ℝ) / l') ^ 4 := by gcongr
        _ = (2 * (L:ℝ)) ^ (v.length + 4) * ((l':ℝ) ^ (v.length + 4))⁻¹ := by rw [← pow_add, div_pow, div_eq_mul_inv]
        _ ≤ _ := by gcongr; nlinarith
    have s3 := (s1.mono (h2 l l0 (by rw [hl']; push_cast; exact le_rfl))).sub (s2.mono (h2 l' l0' (le_mul_of_one_le_left l0'.le L0)))
    have s4 := (hT2 w).1.mulSm s3
    have e : lsB_dl v * ((A - A') * T w) = T w * (lsB_dl v * A - lsB_dl v * A') := by ring
    rw [e]
    refine s4.mono (le_of_eq ?_)
    rw [mul_pow]; push_cast; ring

/-- The last average. -/
theorem lsB_last (P m : ℕ) {l : ℕ} (hl : 1 ≤ l) (hM : l ≤ M) : lsB_Lo (lsB_B (M := M) l (P + 1) m) ((m + 1) * (4 * (P + 1)) * l) ∧
    ∀ v : List (Fin 4 × Bool), v.length ≤ P → lsB_Sm (lsB_dl v * lsB_B (M := M) l (P + 1) m) ((m + 1) * 2 ^ m * 2 ^ P * ((l:ℝ) ^ (v.length + 4))⁻¹) := by
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have V := lsB_A_V (M := M) hl (P + 1)
  set A := lsB_A (M := M) l (P + 1)
  have hN0 : (0:ℝ) ≤ 4 * ((P + 1 : ℕ) : ℝ) * l := by positivity
  refine ⟨?_, fun v hv => ?_⟩
  · have h1 : lsB_Lo (1 - A) (4 * ((P + 1 : ℕ) : ℝ) * l) := (lsB_Lo_one.mono hN0).sub V.2.1
    refine ((lsB_Lo_one.mono (by positivity)).sub (h1.pow (m + 1))).mono (le_of_eq ?_)
    push_cast; ring
  · have e : lsB_dl v * lsB_B (M := M) l (P + 1) m = (∑ k ∈ range (m + 1), (1 - A) ^ k) * (lsB_dl v * A) := by
      have := mul_neg_geom_sum (1 - A) (m + 1)
      rw [lsB_B, ← this]; ring
    rw [e]
    have h1 : lsB_Bd (∑ k ∈ range (m + 1), (1 - A) ^ k) ((m + 1) * 2 ^ m) := by
      refine (lsB_Bd_sum (range (m + 1)) (N := fun _ => (2:ℝ) ^ m) fun k hk => (V.Bd1.pow k).mono ?_).mono (by simp)
      exact (pow_le_pow_right₀ (by norm_num) (by have := mem_range.1 hk; omega) : (2:ℝ) ^ k ≤ 2 ^ m)
    refine (h1.mulSm (lsB_A_Sm hl hM v hv)).mono ?_
    have : (2:ℝ) ^ v.length ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hv
    have e : (2 / (l:ℝ)) ^ v.length * ((l:ℝ) ^ 4)⁻¹ = 2 ^ v.length * ((l:ℝ) ^ (v.length + 4))⁻¹ := by
      rw [div_pow, pow_add]; field_simp
    rw [e, mul_assoc _ ((2:ℝ) ^ P)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)
end Rg
