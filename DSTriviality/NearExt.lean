import DSTriviality.BubGrow

/-!
# Extending the two-point function beyond the correlation length

Below the critical coupling the lower bound (C2) holds only up to a distance `M`.  Adding a small multiple of `(M + 1 + ∑ |v_i|)⁻³` gives a function
that satisfies (C1), (C2), (C5) and (C6) at all distances and differs little from the two-point function at distances much smaller than `M` (`ext_crit`,
`ext_close`).
-/

open Finset

namespace DSTriviality.Flat

open Current

/-- `(M + 1 + ∑ |v_i|)⁻³`. -/
noncomputable def Hn (M : ℕ) (v : Z4) : ℝ := 1 / ((M : ℝ) + 1 + ∑ i, |(v i : ℝ)|) ^ 3

variable {M : ℕ}

lemma Hn_pos (v : Z4) : 0 < Hn M v := by unfold Hn; positivity

lemma Hn_le {v w : Z4} (h : ∑ i, |(v i : ℝ)| ≤ ∑ i, |(w i : ℝ)|) : Hn M w ≤ Hn M v :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3)

lemma abs_nat (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]

lemma sum_abs_le (v : Z4) : ∑ i, |(v i : ℝ)| ≤ 4 * nrm v := by
  refine (sum_le_card_nsmul _ _ (nrm v : ℝ) fun i _ => ?_).trans_eq (by simp)
  rw [abs_nat]; exact_mod_cast le_nrm v i

lemma le_sum_abs (v : Z4) : (nrm v : ℝ) ≤ ∑ i, |(v i : ℝ)| := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty fun i => (v i).natAbs
  have e : nrm v = (v i).natAbs := hi
  rw [e, ← abs_nat]
  exact single_le_sum (f := fun i => |(v i : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)

lemma cube_conv {p : ℝ} (hp : 0 < p) : 0 ≤ 1 / p ^ 3 - 2 * (1 / (p + 1) ^ 3) + 1 / (p + 2) ^ 3 := by
  have e : 1 / p ^ 3 - 2 * (1 / (p + 1) ^ 3) + 1 / (p + 2) ^ 3 = (12 * (p + 1) ^ 4 - 6 * (p + 1) ^ 2 + 2) / (p ^ 3 * (p + 1) ^ 3 * (p + 2) ^ 3) := by
    field_simp; ring
  rw [e]
  refine div_nonneg ?_ (by positivity)
  nlinarith [sq_nonneg ((p + 1) ^ 2 - 1)]

theorem Hn_mon : Mon (Hn M) where
  nonneg v := (Hn_pos v).le
  mono x y h := Hn_le (sum_le_sum fun i _ => by exact_mod_cast h i)
  perm σ x := by unfold Hn; rw [Equiv.sum_comp σ fun i => |(x i : ℝ)|]
  diag i j L z hij hL hz := by
    refine Hn_le ?_
    have s : ∀ x : Z4, ∑ l, |(x l : ℝ)| = |(x i : ℝ)| + (|(x j : ℝ)| + ∑ l ∈ (univ.erase i).erase j, |(x l : ℝ)|) := fun x => by
      rw [add_sum_erase _ (fun l => |(x l : ℝ)|) (mem_erase.2 ⟨hij.symm, mem_univ _⟩), add_sum_erase _ (fun l => |(x l : ℝ)|) (mem_univ _)]
    have o : ∑ l ∈ (univ.erase i).erase j, |(dg i j L z l : ℝ)| = ∑ l ∈ (univ.erase i).erase j, |(z l : ℝ)| := sum_congr rfl fun l hl => by
      rw [dg_o L (ne_of_mem_erase (mem_of_mem_erase hl)) (ne_of_mem_erase hl)]
    rw [s z, s (dg i j L z), dg_i hij, dg_j hij, o]
    have : |z i| + |z j| ≤ |L - z j| + |L - z i| := by
      rcases abs_cases (z i) with h1 | h1 <;> rcases abs_cases (z j) with h2 | h2 <;> rcases abs_cases (L - z j) with h3 | h3 <;>
        rcases abs_cases (L - z i) with h4 | h4 <;> omega
    have : |(z i : ℝ)| + |(z j : ℝ)| ≤ |((L - z j : ℤ) : ℝ)| + |((L - z i : ℤ) : ℝ)| := by exact_mod_cast this
    linarith
  conv y n := by
    have c : ∀ (y : Fin 3 → ℤ) (k : ℕ), Hn M (Fin.cons (k : ℤ) y) = 1 / ((M : ℝ) + 1 + ∑ i, |(y i : ℝ)| + k) ^ 3 := fun y k => by
      unfold Hn
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Int.cast_natCast, Nat.abs_cast]
      congr 2; ring
    have t : ∀ y : Fin 3 → ℤ, 0 ≤ Hn M (Fin.cons (n : ℤ) y) - 2 * Hn M (Fin.cons (n + 1 : ℤ) y) + Hn M (Fin.cons (n + 2 : ℤ) y) := fun y => by
      have h1 := c y n
      have h2 := c y (n + 1)
      have h3 := c y (n + 2)
      push_cast at h1 h2 h3
      rw [h1, h2, h3, ← add_assoc, ← add_assoc]
      exact cube_conv (by positivity)
    linarith [t y, t 0]

/-- `∑_{‖v‖ ≤ r} H(v) ≤ 217 r`. -/
lemma Hn_chi {r : ℕ} (hr : 1 ≤ r) : chiB (Hn M) r ≤ 217 * r := by
  have g : ∀ r : ℕ, chiB (Hn M) r ≤ 1 + 216 * r := fun r => by
    induction r with
    | zero =>
      have z : zb 0 = {0} := by ext v; rw [mem_zb, mem_singleton]; exact ⟨fun k => by by_contra n; have := nrm_pos n; omega, fun k => by rw [k, nrm_zero]⟩
      unfold chiB
      rw [z, sum_singleton]
      unfold Hn
      simp only [Pi.zero_apply, Int.cast_zero, abs_zero, sum_const_zero, add_zero, Nat.cast_zero, mul_zero]
      have m0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    | succ r ih =>
      have s : chiB (Hn M) (r + 1) = ∑ v ∈ zb (r + 1) \ zb r, Hn M v + chiB (Hn M) r := (sum_sdiff (zb_sub (Nat.le_succ r))).symm
      have t : ∑ v ∈ zb (r + 1) \ zb r, Hn M v ≤ 216 := by
        have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        refine (sum_le_card_nsmul _ _ (1 / ((r : ℝ) + 1) ^ 3) fun v hv => ?_).trans ?_
        · have a := mem_sdiff.1 hv
          rw [mem_zb, mem_zb] at a
          have b : (r : ℝ) + 1 ≤ nrm v := by exact_mod_cast (by omega : r + 1 ≤ nrm v)
          have m0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [le_sum_abs v]) 3)
        · rw [nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity)]
          exact shell_card r
      rw [s]; push_cast; linarith
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  linarith [g r]

/-- What is known about the two-point function `G₀` below the critical coupling, with (C2) up to the distance `M`. -/
structure Upto (G₀ : Z4 → ℝ) (J C₁ c₂ c₄ : ℝ) (M : ℕ) : Prop where
  J0 : 0 < J
  mon : Mon G₀
  C3 : Mono4 G₀
  C4 : Slide G₀ c₄
  up : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2
  up0 : J * G₀ 0 ≤ C₁
  lo : ∀ v, v ≠ 0 → nrm v ≤ M → c₂ / (nrm v : ℝ) ^ 3 ≤ J * G₀ v

/-- The extension. -/
noncomputable def Ex (G₀ : Z4 → ℝ) (J c₂ : ℝ) (M : ℕ) (v : Z4) : ℝ := G₀ v + c₂ / J * Hn M v

variable {G₀ : Z4 → ℝ} {J C₁ c₂ c₄ : ℝ}

section
variable (h : Upto G₀ J C₁ c₂ c₄ M) (c0 : 0 < c₂)
include h c0

lemma ex_ge (v : Z4) : G₀ v ≤ Ex G₀ J c₂ M v := by
  have := h.J0; have := Hn_pos (M := M) v
  exact le_add_of_nonneg_right (by positivity)

omit c0 in
lemma ex_mul (v : Z4) : J * Ex G₀ J c₂ M v = J * G₀ v + c₂ * Hn M v := by
  have := h.J0.ne'
  unfold Ex; field_simp

theorem ex_mon : Mon (Ex G₀ J c₂ M) := by
  have d : 0 ≤ c₂ / J := (div_pos c0 h.J0).le
  have a := h.mon
  have b := Hn_mon (M := M)
  refine ⟨fun x => add_nonneg (a.nonneg x) (mul_nonneg d (b.nonneg x)), fun x y k => add_le_add (a.mono x y k) (mul_le_mul_of_nonneg_left (b.mono x y k) d),
    fun σ x => by unfold Ex; rw [a.perm, b.perm], fun i j L z k1 k2 k3 => add_le_add (a.diag i j L z k1 k2 k3) (mul_le_mul_of_nonneg_left (b.diag i j L z k1 k2 k3) d), fun y n => ?_⟩
  have p := a.conv y n
  have q := mul_nonneg d (b.conv y n)
  unfold Ex
  linarith

theorem ex_mono4 : Mono4 (Ex G₀ J c₂ M) := fun v w k => by
  refine add_le_add (h.C3 v w k) (mul_le_mul_of_nonneg_left (Hn_le ?_) (div_pos c0 h.J0).le)
  have : 4 * (nrm v : ℝ) ≤ nrm w := by exact_mod_cast k
  linarith [sum_abs_le v, le_sum_abs w]

theorem ex_bds : Bds (Ex G₀ J c₂ M) J (C₁ + c₂) (c₂ / 125) := by
  have H1 : ∀ v, Hn M v ≤ 1 := fun v => by
    unfold Hn
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith [show 0 ≤ (M : ℝ) from Nat.cast_nonneg _, show 0 ≤ ∑ i, |(v i : ℝ)| by positivity])
  refine ⟨h.J0, by positivity, fun v hv => ?_, ?_, fun v hv => ?_⟩
  · have n1 : (1 : ℝ) ≤ nrm v := by exact_mod_cast nrm_pos hv
    rw [ex_mul h, add_div]
    refine add_le_add (h.up v hv) ?_
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) c0.le
    have m0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    calc (nrm v : ℝ) ^ 2 ≤ (nrm v : ℝ) ^ 3 := pow_le_pow_right₀ n1 (by norm_num)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [le_sum_abs v]) 3
  · rw [ex_mul h]
    exact add_le_add h.up0 (mul_le_of_le_one_right c0.le (H1 0))
  · have n1 : (1 : ℝ) ≤ nrm v := by exact_mod_cast nrm_pos hv
    rw [ex_mul h]
    by_cases k : nrm v ≤ M
    · have a := h.lo v hv k
      have b := mul_pos c0 (Hn_pos (M := M) v)
      have e : c₂ / 125 / (nrm v : ℝ) ^ 3 ≤ c₂ / (nrm v : ℝ) ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    · have a := mul_nonneg h.J0.le (h.mon.nonneg v)
      have k2 : (M : ℝ) + 1 ≤ nrm v := by exact_mod_cast (by omega : M + 1 ≤ nrm v)
      have b : 1 / (5 * (nrm v : ℝ)) ^ 3 ≤ Hn M v := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [sum_abs_le v]) 3)
      have e : c₂ / 125 / (nrm v : ℝ) ^ 3 = c₂ * (1 / (5 * (nrm v : ℝ)) ^ 3) := by field_simp; norm_num
      rw [e]
      have := mul_le_mul_of_nonneg_left b c0.le
      linarith

theorem ex_slide (h4 : 0 ≤ c₄) : Slide (Ex G₀ J c₂ M) (c₄ + 1700) := fun ℓ ℓ' h1 h2 => by
  have J0 := h.J0
  have ℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast h1
  have ℓ2 : (ℓ : ℝ) ≤ ℓ' := by exact_mod_cast h2
  have B := ex_bds h c0
  have m := ex_mon h c0
  have sp : ∀ r, chiB (Ex G₀ J c₂ M) r = chiB G₀ r + c₂ / J * chiB (Hn M) r := fun r => by
    unfold chiB Ex; rw [sum_add_distrib, mul_sum]
  -- a lower bound
  have lo : 16 * (c₂ / 125) * ℓ ≤ J * chiB (Ex G₀ J c₂ M) ℓ := by
    have pt : ∀ v ∈ zb ℓ, c₂ / 125 / (ℓ : ℝ) ^ 3 ≤ J * Ex G₀ J c₂ M v := fun v hv => by
      have g : ∀ v : Z4, v ≠ 0 → nrm v ≤ ℓ → c₂ / 125 / (ℓ : ℝ) ^ 3 ≤ J * Ex G₀ J c₂ M v := fun v k1 k2 => by
        refine le_trans ?_ (B.lo v k1)
        have n1 : (0 : ℝ) < nrm v := by exact_mod_cast nrm_pos k1
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ n1.le (by exact_mod_cast k2) 3)
      by_cases z : v = 0
      · subst z
        refine (g (fun _ => 1) (fun h => by have := congrFun h 0; simp at this) (nrm_le.2 fun i => by simp; omega)).trans ?_
        exact mul_le_mul_of_nonneg_left (m.mono _ _ fun i => by simp) J0.le
      · exact g v z (mem_zb.1 hv)
    have s := card_nsmul_le_sum _ _ _ pt
    rw [← mul_sum, zb_card, nsmul_eq_mul] at s
    push_cast at s
    refine le_trans ?_ s
    calc 16 * (c₂ / 125) * (ℓ : ℝ) = (2 * (ℓ : ℝ)) ^ 4 * (c₂ / 125 / (ℓ : ℝ) ^ 3) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by positivity)
  have a := h.C4 ℓ ℓ' h1 h2
  have b := Hn_chi (M := M) (h1.trans h2)
  have c : c₂ / J * (chiB (Hn M) ℓ' / (ℓ' : ℝ) ^ 2) ≤ 1700 * (chiB (Ex G₀ J c₂ M) ℓ / (ℓ : ℝ) ^ 2) := by
    calc _ ≤ c₂ / J * (217 * ℓ' / (ℓ' : ℝ) ^ 2) := by gcongr
      _ = c₂ / J * 217 * (1 / ℓ') := by field_simp
      _ ≤ c₂ / J * 217 * (1 / ℓ) := by gcongr
      _ = 217 * 125 / 16 * (16 * (c₂ / 125) * ℓ) / (J * ℓ ^ 2) := by field_simp
      _ ≤ 217 * 125 / 16 * (J * chiB (Ex G₀ J c₂ M) ℓ) / (J * ℓ ^ 2) := by gcongr
      _ = 217 * 125 / 16 * (chiB (Ex G₀ J c₂ M) ℓ / (ℓ : ℝ) ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (chiB_nonneg m.nonneg _) (by positivity))
  have d : chiB G₀ ℓ / (ℓ : ℝ) ^ 2 ≤ chiB (Ex G₀ J c₂ M) ℓ / (ℓ : ℝ) ^ 2 := div_le_div_of_nonneg_right (sum_le_sum fun v _ => ex_ge h c0 v) (by positivity)
  rw [sp ℓ', add_div, mul_div_assoc, add_mul]
  exact add_le_add (a.trans (mul_le_mul_of_nonneg_left d h4)) c

/-- At distances much smaller than `M` the extension is close to `G₀`. -/
theorem ex_close {L : ℕ} (hL : 1 ≤ L) (hM : 2 * L ≤ M) (v : Z4) (hv : nrm v ≤ 2 * L) : |G₀ v / Ex G₀ J c₂ M v - 1| ≤ 2 * L / M := by
  have J0 := h.J0
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have M1 : 2 * (L : ℝ) ≤ M := by exact_mod_cast hM
  have M0 : (0 : ℝ) < M := by linarith
  have low : c₂ / (2 * (L : ℝ)) ^ 3 ≤ J * G₀ v := by
    have g : ∀ v : Z4, v ≠ 0 → nrm v ≤ 2 * L → c₂ / (2 * (L : ℝ)) ^ 3 ≤ J * G₀ v := fun v k1 k2 => by
      refine le_trans ?_ (h.lo v k1 (k2.trans hM))
      have n1 : (0 : ℝ) < nrm v := by exact_mod_cast nrm_pos k1
      exact div_le_div_of_nonneg_left c0.le (by positivity) (pow_le_pow_left₀ n1.le (by exact_mod_cast k2) 3)
    by_cases z : v = 0
    · subst z
      refine (g (fun _ => 1) (fun h => by have := congrFun h 0; simp at this) (nrm_le.2 fun i => by simp; omega)).trans ?_
      exact mul_le_mul_of_nonneg_left (h.mon.mono _ _ fun i => by simp) J0.le
    · exact g v z hv
  have hH : Hn M v ≤ 1 / (M : ℝ) ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ M0.le (by linarith [show 0 ≤ ∑ i, |(v i : ℝ)| by positivity]) 3)
  have e0 : 0 < J * Ex G₀ J c₂ M v := by
    rw [ex_mul h]; exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by positivity) low) (mul_pos c0 (Hn_pos _)).le
  have e1 : 0 < Ex G₀ J c₂ M v := pos_of_mul_pos_right e0 J0.le
  have r : (2 * (L : ℝ) / M) ≤ 1 := (div_le_one M0).2 M1
  have key : c₂ * Hn M v ≤ 2 * L / M * (J * Ex G₀ J c₂ M v) := by
    calc c₂ * Hn M v ≤ c₂ * (1 / (M : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hH c0.le
      _ = (2 * (L : ℝ) / M) ^ 3 * (c₂ / (2 * (L : ℝ)) ^ 3) := by field_simp
      _ ≤ 2 * L / M * (c₂ / (2 * (L : ℝ)) ^ 3) := mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) r (by norm_num)) (by positivity)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (low.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (ex_ge h c0 v) J0.le
  have s : G₀ v / Ex G₀ J c₂ M v - 1 = -(c₂ * Hn M v / (J * Ex G₀ J c₂ M v)) := by
    rw [div_sub_one e1.ne', ← neg_div]
    rw [div_eq_div_iff e1.ne' e0.ne']
    have := ex_mul h v
    linear_combination (Ex G₀ J c₂ M v) * (-this)
  rw [s, abs_neg, abs_of_nonneg (div_nonneg (mul_pos c0 (Hn_pos _)).le e0.le), div_le_iff₀ e0]
  exact key

end

/-- (C5), (C6) and the lower bound in (C1) with uniform constants. -/
theorem crit_unif {c₄ C₁ c₂ : ℝ} (h4 : 1 ≤ c₄) (C0 : 0 < C₁) (c0 : 0 < c₂) : ∃ P c₀ c₅ c₆ : ℝ, 0 ≤ c₆ ∧
    ∀ {G : Z4 → ℝ} {J : ℝ}, Mon G → Mono4 G → Slide G c₄ → Bds G J C₁ c₂ → 1 / 8 ≤ J * G 0 → Crit G J P c₀ c₅ c₆ := by
  obtain ⟨P, c₀, c₅, P0, c00, c50, C5⟩ := many_unif h4 C0 c0
  obtain ⟨c₆, c60, C6⟩ := grow_unif (P := P) h4 c00 c50
  refine ⟨P, c₀, c₅, c₆, c60, fun {G J} M m4 sl B h => ?_⟩
  have k := C5 M m4 sl B
  exact ⟨P0, c00, c50, c60, k, C6 M.nonneg (fun v => M.mono _ _ fun i => by simp) m4 sl k, h⟩

end DSTriviality.Flat
