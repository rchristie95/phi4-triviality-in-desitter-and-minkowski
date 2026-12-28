import FixedCoupling.RgLsB5
/-!
Package S4b (second half), part 8: the kernels `lsB_k` of a family of polymer functions: row and column sums with exponential weights.
-/
open Finset
namespace Rg
variable {L N j : ℕ} [NeZero L]

open Classical in
/-- `k(x,y) = S^{-4n} ∑_Y 1{Y conn., x ∈ Y, y_l near Y} W(|Y|)`. -/
noncomputable def lsB_k (j K : ℕ) (W : ℕ → ℝ) (n : ℕ) (x : norm_Site 4 (L ^ N)) (y : Fin n → norm_Site 4 (L ^ N)) : ℝ :=
  ((((L:ℝ) ^ j) ^ 4) ^ n)⁻¹ * ∑ Y : Finset (st_Blk L N j), if (Conn (st_G L N j) Y ∧ lsB_N 0 Y x) ∧ ∀ l, lsB_N K Y (y l) then W Y.card else 0

lemma lsB_k_nonneg {K : ℕ} {W : ℕ → ℝ} (hW : ∀ k, 0 ≤ W k) (n) (x : norm_Site 4 (L ^ N)) (y) : 0 ≤ lsB_k j K W n x y :=
  mul_nonneg (by positivity) (sum_nonneg fun Y _ => by split_ifs; exacts [hW _, le_rfl])

lemma lsB_expN (hj : j ≤ N) {K : ℕ} {Y : Finset (st_Blk L N j)} (hY : Conn (st_G L N j) Y) {x y : norm_Site 4 (L ^ N)} (hx : lsB_N 0 Y x) (hy : lsB_N K Y y) :
    Real.exp (cov_len (y - x) / (100 * (L:ℝ) ^ j)) ≤ Real.exp ((K + Y.card + 1) / 25) := by
  have S0 : (0:ℝ) < (L:ℝ) ^ j := pow_pos (by exact_mod_cast NeZero.pos L) j
  refine Real.exp_le_exp.2 ?_
  have h : (cov_len (y - x) : ℝ) ≤ 4 * (0 + K + Y.card + 1) * (L:ℝ) ^ j := by exact_mod_cast lsB_N_len hj hY hx hy
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

theorem lsB_k_sums (K mm : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ (L N j : ℕ) [NeZero L], j ≤ N → ∀ (w0 : ℝ) (W : ℕ → ℝ), 0 ≤ w0 → (∀ k, 0 ≤ W k) →
    (∀ k : ℕ, W k ≤ w0 * Real.exp (k / 25) * (1 / 10) ^ (5 * k)) → ∀ n, 1 ≤ n → n ≤ mm →
    (∀ (x : norm_Site 4 (L ^ N)) (l : Fin n), ∑ y, lsB_k j K W n x y * Real.exp (cov_len (y l - x) / (100 * (L:ℝ) ^ j)) ≤ A * w0) ∧
    ∀ (l : Fin n) (z : norm_Site 4 (L ^ N)), ∑ x, ∑ y, (if y l = z then lsB_k j K W n x y * Real.exp (cov_len (z - x) / (100 * (L:ℝ) ^ j)) else 0) ≤ A * w0 := by
  classical
  obtain ⟨C, C0, hC⟩ := lsB_num mm
  set cK : ℝ := (2 * K + 1) ^ 4 with hcK
  have c1 : 1 ≤ cK := one_le_pow₀ (by linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)])
  clear_value cK
  set D : ℝ := Real.exp ((K + 1) / 25) * cK ^ mm * C with hD
  have D0 : 0 < D := by positivity
  refine ⟨cK * (2 * D), by positivity, fun L N j _ hj w0 W w00 W0 hW n hn hn' => ?_⟩
  have S0 : (0:ℝ) < (L:ℝ) ^ j := pow_pos (by exact_mod_cast NeZero.pos L) j
  set S : ℝ := (L:ℝ) ^ j with hS
  set v : ℕ → ℝ := fun k => W k * Real.exp ((K + k + 1) / 25) * (cK * k) ^ n with hv
  have v0 : ∀ k, 0 ≤ v k := fun k => by have := W0 k; positivity
  have hvb : ∀ k, v k ≤ (w0 * D) * (1 / 12800) ^ k := fun k => by
    have a1 : (cK * k) ^ n ≤ cK ^ mm * (k:ℝ) ^ mm := by
      rw [mul_pow]
      have : (k:ℝ) ^ n ≤ (k:ℝ) ^ mm := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [show n ≠ 0 by omega]
        · exact pow_le_pow_right₀ (by exact_mod_cast hk) hn'
      gcongr
    have a2 : Real.exp ((K + k + 1) / 25) * Real.exp (k / 25) ≤ Real.exp ((K + 1) / 25) * Real.exp (3 / 10 * k) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    calc v k ≤ (w0 * Real.exp (k / 25) * (1 / 10) ^ (5 * k)) * Real.exp ((K + k + 1) / 25) * (cK ^ mm * (k:ℝ) ^ mm) := by
          simp only [hv]; gcongr; exact hW k
      _ = w0 * (Real.exp ((K + k + 1) / 25) * Real.exp (k / 25)) * cK ^ mm * ((k:ℝ) ^ mm * (1 / 10) ^ (5 * k)) := by ring
      _ ≤ w0 * (Real.exp ((K + 1) / 25) * Real.exp (3 / 10 * k)) * cK ^ mm * ((k:ℝ) ^ mm * (1 / 10) ^ (5 * k)) := by gcongr
      _ = w0 * Real.exp ((K + 1) / 25) * cK ^ mm * ((k:ℝ) ^ mm * Real.exp (3 / 10 * k) * (1 / 10) ^ (5 * k)) := by ring
      _ ≤ w0 * Real.exp ((K + 1) / 25) * cK ^ mm * (C * (1 / 12800) ^ k) := mul_le_mul_of_nonneg_left (hC k) (by positivity)
      _ = _ := by rw [hD]; ring
  have hcard : ∀ (Y : Finset (st_Blk L N j)) (K' : ℕ), K' ≤ K → ((univ.filter fun x => lsB_N K' Y x).card : ℝ) ≤ cK * Y.card * S ^ 4 := fun Y K' hK' => by
    have h1 : (univ.filter fun x => lsB_N K' Y x) ⊆ univ.filter fun x => lsB_N K Y x := fun x hx => by
      obtain ⟨b, hb, h⟩ := (mem_filter.1 hx).2
      exact mem_filter.2 ⟨mem_univ _, b, hb, bnd_box_mono hK' _ h⟩
    have h2 : ((univ.filter fun x => lsB_N K' Y x).card : ℝ) ≤ (((2 * K + 1) ^ 4 * Y.card * (L ^ j) ^ 4 : ℕ) : ℝ) := Nat.cast_le.2 ((card_le_card h1).trans (lsB_N_card hj K Y))
    refine h2.trans (le_of_eq ?_)
    rw [hcK, hS]; push_cast; ring
  have hE : ∀ Y : Finset (st_Blk L N j), 0 ≤ W Y.card * Real.exp ((K + Y.card + 1) / 25) := fun Y => by have := W0 Y.card; positivity
  have hfin : ∀ Y : Finset (st_Blk L N j), ((S ^ 4) ^ n)⁻¹ * (W Y.card * Real.exp ((K + Y.card + 1) / 25) * (cK * Y.card * S ^ 4) ^ n) = v Y.card := fun Y => by
    simp only [hv]; rw [mul_pow _ (S ^ 4)]; field_simp
  refine ⟨fun x l => ?_, fun l z => ?_⟩
  · have h1 : ∀ y : Fin n → norm_Site 4 (L ^ N), lsB_k j K W n x y * Real.exp (cov_len (y l - x) / (100 * S)) ≤
        ∑ Y : Finset (st_Blk L N j), if Conn (st_G L N j) Y ∧ lsB_N 0 Y x then ((S ^ 4) ^ n)⁻¹ * (W Y.card * Real.exp ((K + Y.card + 1) / 25) * if ∀ l, lsB_N K Y (y l) then 1 else 0) else 0 := fun y => by
      rw [lsB_k, mul_assoc, sum_mul, mul_sum]
      refine sum_le_sum fun Y _ => ?_
      by_cases h : Conn (st_G L N j) Y ∧ lsB_N 0 Y x
      · by_cases h' : ∀ l, lsB_N K Y (y l)
        · rw [ite_eq_left ⟨h, h'⟩, ite_eq_left h, ite_eq_left h', mul_one]
          have := lsB_expN hj h.1 h.2 (h' l); have := W0 Y.card
          gcongr
        · rw [ite_eq_right (fun q => h' q.2), ite_eq_left h, ite_eq_right h']; simp
      · rw [ite_eq_right (fun q => h q.1), ite_eq_right h]; simp
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    rw [sum_comm]
    have h2 : ∀ Y : Finset (st_Blk L N j), (∑ y : Fin n → norm_Site 4 (L ^ N), if Conn (st_G L N j) Y ∧ lsB_N 0 Y x then
        ((S ^ 4) ^ n)⁻¹ * (W Y.card * Real.exp ((K + Y.card + 1) / 25) * if ∀ l, lsB_N K Y (y l) then 1 else 0) else 0) ≤
        if Conn (st_G L N j) Y ∧ lsB_N 0 Y x then v Y.card else 0 := fun Y => by
      split_ifs with h
      · rw [← mul_sum, ← mul_sum, sum_boole, ← hfin Y]
        have h3 : (univ.filter fun y : Fin n → norm_Site 4 (L ^ N) => ∀ l, lsB_N K Y (y l)) = Fintype.piFinset fun _ => univ.filter fun x => lsB_N K Y x := by
          ext y; simp [Fintype.mem_piFinset]
        rw [h3, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
        have := hcard Y K le_rfl; have := hE Y
        gcongr
      · simp
    refine (sum_le_sum fun Y _ => h2 Y).trans ?_
    rw [← sum_filter]
    refine (lsB_animalN 0 x v v0 (w0 * D) (by positivity) hvb).trans ?_
    norm_num
    have : w0 * D ≤ cK * (w0 * D) := le_mul_of_one_le_left (by positivity) c1
    nlinarith
  · have h1 : ∀ (x) (y : Fin n → norm_Site 4 (L ^ N)), (if y l = z then lsB_k j K W n x y * Real.exp (cov_len (z - x) / (100 * S)) else 0) ≤
        ∑ Y : Finset (st_Blk L N j), if Conn (st_G L N j) Y ∧ lsB_N K Y z then ((S ^ 4) ^ n)⁻¹ * (W Y.card * Real.exp ((K + Y.card + 1) / 25) *
          ((if lsB_N 0 Y x then 1 else 0) * if y l = z ∧ ∀ l, lsB_N K Y (y l) then 1 else 0)) else 0 := fun x y => by
      by_cases hy : y l = z
      · rw [ite_eq_left hy, lsB_k, mul_assoc, sum_mul, mul_sum]
        refine sum_le_sum fun Y _ => ?_
        by_cases h : (Conn (st_G L N j) Y ∧ lsB_N 0 Y x) ∧ ∀ l, lsB_N K Y (y l)
        · have hz : lsB_N K Y z := hy ▸ h.2 l
          rw [ite_eq_left h, ite_eq_left ⟨h.1.1, hz⟩, ite_eq_left h.1.2, ite_eq_left ⟨hy, h.2⟩, mul_one, mul_one]
          have := lsB_expN hj h.1.1 h.1.2 hz; have := W0 Y.card
          gcongr
        · rw [ite_eq_right h, zero_mul, mul_zero]
          split_ifs <;> first | exact le_rfl | (have := hE Y; positivity)
      · rw [ite_eq_right hy]
        refine sum_nonneg fun Y _ => ?_
        have := hE Y
        split_ifs <;> positivity
    refine (sum_le_sum fun x _ => (sum_le_sum fun y _ => h1 x y).trans (le_of_eq sum_comm)).trans ?_
    rw [sum_comm]
    have h2 : ∀ Y : Finset (st_Blk L N j), (∑ x : norm_Site 4 (L ^ N), ∑ y : Fin n → norm_Site 4 (L ^ N), if Conn (st_G L N j) Y ∧ lsB_N K Y z then ((S ^ 4) ^ n)⁻¹ * (W Y.card * Real.exp ((K + Y.card + 1) / 25) *
          ((if lsB_N 0 Y x then 1 else 0) * if y l = z ∧ ∀ l, lsB_N K Y (y l) then 1 else 0)) else 0) ≤
        if Conn (st_G L N j) Y ∧ lsB_N K Y z then v Y.card else 0 := fun Y => by
      split_ifs with h
      · simp only [← mul_sum]
        rw [← sum_mul, sum_boole, sum_boole, ← hfin Y]
        have h3 : (univ.filter fun y : Fin n → norm_Site 4 (L ^ N) => y l = z ∧ ∀ l, lsB_N K Y (y l)) ⊆
            Fintype.piFinset fun l' => if l' = l then {z} else univ.filter fun x => lsB_N K Y x := fun y hy => by
          obtain ⟨a1, a2⟩ := (mem_filter.1 hy).2
          refine Fintype.mem_piFinset.2 fun l' => ?_
          split_ifs with q
          · rw [q, a1]; simp
          · exact mem_filter.2 ⟨mem_univ _, a2 l'⟩
        have h4 : ((univ.filter fun y : Fin n → norm_Site 4 (L ^ N) => y l = z ∧ ∀ l, lsB_N K Y (y l)).card : ℝ) ≤ (cK * Y.card * S ^ 4) ^ (n - 1) := by
          refine (Nat.cast_le.2 (card_le_card h3)).trans ?_
          rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ l), ite_eq_left rfl, card_singleton, one_mul,
            prod_congr rfl fun l' hl' => by rw [ite_eq_right (mem_erase.1 hl').1], prod_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin, Nat.cast_pow]
          have := hcard Y K le_rfl
          gcongr
        have h5 := hcard Y 0 (Nat.zero_le _)
        have h6 := hE Y
        have h7 : (0:ℝ) ≤ cK * Y.card * S ^ 4 := by positivity
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h6) (by positivity)
        calc _ ≤ (cK * Y.card * S ^ 4) * (cK * Y.card * S ^ 4) ^ (n - 1) := mul_le_mul h5 h4 (by positivity) h7
          _ = _ := by rw [← pow_succ']; congr 1; omega
      · simp
    refine (sum_le_sum fun Y _ => h2 Y).trans ?_
    rw [← sum_filter]
    exact (lsB_animalN K z v v0 (w0 * D) (by positivity) hvb).trans (le_of_eq (by rw [hcK]; ring))
end Rg
