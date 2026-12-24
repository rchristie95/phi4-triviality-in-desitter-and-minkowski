module

public import DSTriviality.LightEq

/-!
# The ratios of the heights `z^α` and the correction near the wall
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace Light

/-- Expansion of `(1 ± x)^α`. -/
lemma rat_exp (α : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → |(1 + x) ^ α - (1 - x) ^ α - 2 * α * x| ≤ C * x ^ 3 ∧ |(1 + x) ^ α + (1 - x) ^ α - 2| ≤ C * x ^ 2 := by
  set k := |α * (α - 1) * (α - 2) * (α - 3)| * 2 ^ |α - 4| with hk
  have k0 : 0 ≤ k := by positivity
  refine ⟨|α * (α - 1) * (α - 2)| + |α * (α - 1)| + 2 * k, by positivity, fun x x0 x1 => ?_⟩
  have pos : ∀ s : ℝ, |s| ≤ 1 → 1 / 2 ≤ 1 + s * x ∧ 1 + s * x ≤ 2 := fun s hs => by have := abs_le.1 hs; constructor <;> nlinarith
  have der : ∀ (c q s : ℝ), |s| ≤ 1 → HasDerivAt (fun s => c * (1 + s * x) ^ q) (c * q * x * (1 + s * x) ^ (q - 1)) s := fun c q s hs => by
    have h0 : 1 + s * x ≠ 0 := by have := (pos s hs).1; intro h; linarith
    have := ((((hasDerivAt_id' s).mul_const x).const_add 1).rpow_const (p := q) (Or.inl h0)).const_mul c
    exact this.congr_deriv (by ring)
  have bd : ∀ s : ℝ, |s| ≤ 1 → (1 + s * x) ^ (α - 4) ≤ 2 ^ |α - 4| := fun s hs => by
    obtain ⟨h1, h2⟩ := pos s hs
    rcases le_total 0 (α - 4) with h | h
    · rw [abs_of_nonneg h]; exact Real.rpow_le_rpow (by linarith) h2 h
    · rw [abs_of_nonpos h]
      calc _ ≤ (1 / 2 : ℝ) ^ (α - 4) := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 h
        _ = _ := by rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
  have T : ∀ σ : ℝ, |σ| ≤ 1 → |(1 + σ * x) ^ α - (1 + σ * (α * x) + σ ^ 2 / 2 * (α * (α - 1) * x ^ 2) + σ ^ 3 / 6 * (α * (α - 1) * (α - 2) * x ^ 3))| ≤ k * x ^ 4 := fun σ hσ => by
    have := tay (f := fun s => 1 * (1 + s * x) ^ α) (f1 := fun s => (1 * α * x) * (1 + s * x) ^ (α - 1)) (f2 := fun s => (1 * α * x * (α - 1) * x) * (1 + s * x) ^ (α - 1 - 1))
      (f3 := fun s => (1 * α * x * (α - 1) * x * (α - 1 - 1) * x) * (1 + s * x) ^ (α - 1 - 1 - 1)) (f4 := fun s => (1 * α * x * (α - 1) * x * (α - 1 - 1) * x * (α - 1 - 1 - 1) * x) * (1 + s * x) ^ (α - 1 - 1 - 1 - 1)) (M := k * x ^ 4)
      (fun s hs => der _ _ s hs) (fun s hs => der _ _ s hs) (fun s hs => der _ _ s hs) (fun s hs => der _ _ s hs) (fun s hs => by
        have p := (pos s hs).1
        rw [show α - 1 - 1 - 1 - 1 = α - 4 by ring, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) (α - 4))]
        rw [show 1 * α * x * (α - 1) * x * (α - 1 - 1) * x * (α - 1 - 1 - 1) * x = α * (α - 1) * (α - 2) * (α - 3) * x ^ 4 by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
        calc _ ≤ |α * (α - 1) * (α - 2) * (α - 3)| * x ^ 4 * 2 ^ |α - 4| := by gcongr; exact bd s hs
          _ = _ := by rw [hk]; ring) hσ
    simp only [zero_mul, add_zero, Real.one_rpow, one_mul, mul_one] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  have t1 := T 1 (by simp)
  have t2 := T (-1) (by simp)
  rw [one_mul] at t1
  rw [show 1 + -1 * x = 1 - x by ring] at t2
  have x4 : k * x ^ 4 ≤ k * x ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one x0 (by linarith) (by norm_num)) k0
  have x32 : k * x ^ 3 ≤ k * x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one x0 (by linarith) (by norm_num)) k0
  have a1 := abs_le.1 (le_refl |α * (α - 1) * (α - 2)|)
  have a2 := abs_le.1 (le_refl |α * (α - 1)|)
  have y3 : 0 ≤ x ^ 3 := by positivity
  have y2 : 0 ≤ x ^ 2 := by positivity
  rw [abs_le] at t1 t2
  have u1 := mul_le_mul_of_nonneg_right a1.2 y3
  have u2 := mul_le_mul_of_nonneg_right a1.1 y3
  have u3 := mul_le_mul_of_nonneg_right a2.2 y2
  have u4 := mul_le_mul_of_nonneg_right a2.1 y2
  have q1 := mul_nonneg (abs_nonneg (α * (α - 1) * (α - 2))) y3
  have q2 := mul_nonneg (abs_nonneg (α * (α - 1) * (α - 2))) y2
  have q3 := mul_nonneg (abs_nonneg (α * (α - 1))) y3
  have q4 := mul_nonneg (abs_nonneg (α * (α - 1))) y2
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [t1.1, t1.2, t2.1, t2.2]

/-- The ratios at the height `k`. -/
noncomputable def rup (α : ℝ) (k : ℤ) : ℝ := ((k : ℝ) + 1) ^ α / (k : ℝ) ^ α
noncomputable def rdn (α : ℝ) (k : ℤ) : ℝ := if k = 1 then 0 else ((k : ℝ) - 1) ^ α / (k : ℝ) ^ α

lemma rat_ok (α : ℝ) : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ k : ℤ, 1 ≤ k → Rat α κ (rup α k) (rdn α k) k := by
  obtain ⟨C, C0, h⟩ := rat_exp α
  have p2 := Real.rpow_pos_of_pos two_pos α
  refine ⟨C + 2 * |α| + 2 ^ α + 4, by have := abs_nonneg α; linarith, fun k hk => ?_⟩
  set κ := C + 2 * |α| + 2 ^ α + 4 with hκ
  have a0 := abs_nonneg α
  have aa := abs_le.1 (le_refl |α|)
  by_cases k1 : k = 1
  · subst k1
    have e1 : rup α 1 = 2 ^ α := by unfold rup; norm_num
    have e2 : rdn α 1 = 0 := by unfold rdn; simp
    rw [e1, e2]
    constructor <;> (try simp only [Int.cast_one, one_pow, div_one, sub_zero, add_zero, abs_zero]) <;> (try rw [abs_le]) <;> (try constructor) <;> linarith [aa.1, aa.2]
  · have k2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have z0 : (0:ℝ) < k := by linarith
    set x := 1 / (k : ℝ) with hx
    have x0 : 0 < x := by positivity
    have x1 : x ≤ 1 / 2 := one_div_le_one_div_of_le two_pos k2
    have e1 : rup α k = (1 + x) ^ α := by unfold rup; rw [← Real.div_rpow (by linarith) z0.le]; congr 1; rw [hx]; field_simp
    have e2 : rdn α k = (1 - x) ^ α := by unfold rdn; rw [ite_eq_right k1, ← Real.div_rpow (by linarith) z0.le]; congr 1; rw [hx]; field_simp
    obtain ⟨h1, h2⟩ := h x x0.le x1
    have p1 := Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) α
    have p2' := Real.rpow_nonneg (by linarith : 0 ≤ 1 - x) α
    have x2 : x ^ 2 ≤ 1 := by nlinarith
    have x3 : x ^ 3 ≤ x := by nlinarith
    have cx2 : C * x ^ 2 ≤ C := by nlinarith
    have cx3 : C * x ^ 3 ≤ C * x := by gcongr
    have hd : ∀ m : ℕ, κ / (k : ℝ) ^ m = κ * x ^ m := fun m => by rw [hx, one_div, inv_pow, div_eq_mul_inv]
    have hd1 : κ / (k : ℝ) = κ * x := by rw [hx]; ring
    have ax : |α| * x ≤ |α| := by nlinarith
    have κC : C ≤ κ := by linarith
    have t : 2 * α / (k : ℝ) = 2 * α * x := by rw [hx]; ring
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    have ax1 := mul_le_mul_of_nonneg_right aa.1 x0.le
    have ax2 := mul_le_mul_of_nonneg_right aa.2 x0.le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, abs_of_nonneg p1]; linarith [h2'.2]
    · rw [e2, abs_of_nonneg p2']; linarith [h2'.2]
    · rw [e1, e2, hd1, abs_le]
      have : (C + 2 * |α|) * x ≤ κ * x := mul_le_mul_of_nonneg_right (by linarith) x0.le
      constructor <;> nlinarith [h1'.1, h1'.2]
    · rw [e1, e2, t, hd]; exact h1.trans (mul_le_mul_of_nonneg_right κC (by positivity))
    · rw [e1, e2, hd]; exact h2.trans (mul_le_mul_of_nonneg_right κC (by positivity))

/-- The correction: minus the function with flux `k^β`. -/
noncomputable def om (α β : ℝ) (k : ℤ) : ℝ := -∑ j ∈ Finset.Ico 1 k, (j : ℝ) ^ β / ((j : ℝ) ^ α * ((j : ℝ) + 1) ^ α)

lemma om_succ (α β : ℝ) {k : ℤ} (hk : 1 ≤ k) : om α β (k + 1) = om α β k - (k : ℝ) ^ β / ((k : ℝ) ^ α * ((k : ℝ) + 1) ^ α) := by
  unfold om
  have : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [this, Finset.sum_insert (by simp)]; ring

lemma om_np (α β : ℝ) (k : ℤ) : om α β k ≤ 0 := by
  refine neg_nonpos.2 (Finset.sum_nonneg fun j hj => ?_)
  have : (1:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
  positivity

/-- The powers of `k` and `k + 1` are comparable. -/
lemma pow_cmp (α : ℝ) {x : ℝ} (hx : 1 ≤ x) : (x + 1) ^ α ≤ 2 ^ |α| * x ^ α ∧ x ^ α ≤ 2 ^ |α| * (x + 1) ^ α := by
  have x0 : 0 < x := by linarith
  have one : (1:ℝ) ≤ 2 ^ |α| := Real.one_le_rpow one_le_two (abs_nonneg α)
  have q1 := Real.rpow_pos_of_pos x0 α
  have q2 := Real.rpow_pos_of_pos (by linarith : 0 < x + 1) α
  rcases le_total 0 α with h | h
  · have m := Real.rpow_le_rpow x0.le (by linarith : x ≤ x + 1) h
    refine ⟨?_, by nlinarith⟩
    rw [abs_of_nonneg h, ← Real.mul_rpow two_pos.le x0.le]; exact Real.rpow_le_rpow (by linarith) (by linarith) h
  · have m := Real.rpow_le_rpow_of_nonpos x0 (by linarith : x ≤ x + 1) h
    refine ⟨by nlinarith, ?_⟩
    have := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x + 1) (by linarith : x + 1 ≤ 2 * x) h
    rw [Real.mul_rpow two_pos.le x0.le] at this
    calc x ^ α = 2 ^ |α| * (2 ^ α * x ^ α) := by rw [abs_of_nonpos h, ← mul_assoc, ← Real.rpow_add two_pos]; simp
      _ ≤ _ := by gcongr

/-- The bounds on the correction, with `γ = β + 1 - 2α ≥ 1`. -/
lemma om_bd {α β : ℝ} (hβ : 0 < β) (hγ : 0 ≤ β - 2 * α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, 1 ≤ k →
    |om α β k| ≤ C * (k : ℝ) ^ (β - 2 * α + 1) ∧ |om α β (k + 1) - om α β k| ≤ C * (k : ℝ) ^ (β - 2 * α) ∧ (k ≠ 1 → |om α β (k - 1) - om α β k| ≤ C * (k : ℝ) ^ (β - 2 * α)) ∧
    min 1 β * ((k : ℝ) ^ 2)⁻¹ ≤ -(rup α k * (om α β (k + 1) - om α β k) + rdn α k * (om α β (k - 1) - om α β k)) := by
  set C := (2:ℝ) ^ |α| with hC
  have C0 : 0 < C := by positivity
  have term : ∀ j : ℤ, 1 ≤ j → 0 ≤ (j : ℝ) ^ β / ((j : ℝ) ^ α * ((j : ℝ) + 1) ^ α) ∧ (j : ℝ) ^ β / ((j : ℝ) ^ α * ((j : ℝ) + 1) ^ α) ≤ C * (j : ℝ) ^ (β - 2 * α) := fun j hj => by
    have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have j0 : (0:ℝ) < j := by linarith
    have q1 := Real.rpow_pos_of_pos j0 α
    have q2 := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < j + 1) α
    have q3 := Real.rpow_pos_of_pos j0 β
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have e : (j : ℝ) ^ (β - 2 * α) * ((j : ℝ) ^ α * (j : ℝ) ^ α) = (j : ℝ) ^ β := by rw [← Real.rpow_add j0, ← Real.rpow_add j0]; congr 1; ring
    have := (pow_cmp α j1).2
    calc (j : ℝ) ^ β = (j : ℝ) ^ (β - 2 * α) * ((j : ℝ) ^ α * (j : ℝ) ^ α) := e.symm
      _ ≤ (j : ℝ) ^ (β - 2 * α) * ((j : ℝ) ^ α * (C * ((j : ℝ) + 1) ^ α)) := by gcongr
      _ = _ := by ring
  refine ⟨C, C0.le, fun k hk => ?_⟩
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  have up := om_succ α β hk
  refine ⟨?_, ?_, fun kn => ?_, ?_⟩
  · unfold om
    rw [abs_neg, abs_of_nonneg (Finset.sum_nonneg fun j hj => (term j (Finset.mem_Ico.1 hj).1).1)]
    calc _ ≤ ∑ _j ∈ Finset.Ico 1 k, C * (k : ℝ) ^ (β - 2 * α) := Finset.sum_le_sum fun j hj => (term j (Finset.mem_Ico.1 hj).1).2.trans (by
          have j1 := (Finset.mem_Ico.1 hj)
          have : (1:ℝ) ≤ j := by exact_mod_cast j1.1
          gcongr; exact_mod_cast j1.2.le)
      _ = ((k - 1).toNat : ℝ) * (C * (k : ℝ) ^ (β - 2 * α)) := by rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (C * (k : ℝ) ^ (β - 2 * α)) := by
          have : ((k - 1).toNat : ℝ) = k - 1 := by
            have : (((k - 1).toNat : ℤ) : ℝ) = ((k - 1 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
            push_cast at this; exact this
          rw [this]; gcongr; linarith
      _ = _ := by rw [Real.rpow_add k0, Real.rpow_one]; ring
  · rw [up, sub_sub_cancel_left, abs_neg, abs_of_nonneg (term k hk).1]; exact (term k hk).2
  · have dn := om_succ α β (by omega : 1 ≤ k - 1)
    rw [sub_add_cancel] at dn
    rw [dn, sub_sub_cancel, abs_of_nonneg (term (k - 1) (by omega)).1]
    refine (term (k - 1) (by omega)).2.trans ?_
    have : (1:ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
    gcongr; push_cast; linarith
  · have q1 := Real.rpow_pos_of_pos k0 α
    have q2 := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < k + 1) α
    have a1 : rup α k * (om α β (k + 1) - om α β k) = -((k : ℝ) ^ β / ((k : ℝ) ^ α * (k : ℝ) ^ α)) := by
      rw [up]; unfold rup; field_simp; ring
    have a2 : rdn α k * (om α β (k - 1) - om α β k) = ((k : ℝ) - 1) ^ β / ((k : ℝ) ^ α * (k : ℝ) ^ α) := by
      by_cases kn : k = 1
      · subst kn; unfold rdn; simp [Real.zero_rpow hβ.ne']
      · have dn := om_succ α β (by omega : 1 ≤ k - 1)
        rw [sub_add_cancel] at dn
        have k2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        have q3 := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < k - 1) α
        rw [dn]; unfold rdn; rw [ite_eq_right kn]; push_cast; rw [sub_add_cancel]; field_simp; ring
    rw [a1, a2]
    -- the difference of the powers
    have key : min 1 β * ((k : ℝ) ^ β * (k : ℝ)⁻¹) ≤ (k : ℝ) ^ β - ((k : ℝ) - 1) ^ β := by
      have x0 : 0 ≤ 1 - (k : ℝ)⁻¹ := by have := inv_le_one_of_one_le₀ k1; linarith
      have e : ((k : ℝ) - 1) ^ β = (k : ℝ) ^ β * (1 - (k : ℝ)⁻¹) ^ β := by rw [← Real.mul_rpow k0.le x0]; congr 1; field_simp
      have b : (1 - (k : ℝ)⁻¹) ^ β ≤ 1 - min 1 β * (k : ℝ)⁻¹ := by
        rcases le_total 1 β with h | h
        · rw [min_eq_left h, one_mul]
          have := Real.rpow_le_rpow_of_exponent_ge_of_imp x0 (by have := inv_pos.2 k0; linarith) h (fun _ _ => by linarith)
          rwa [Real.rpow_one] at this
        · rw [min_eq_right h]
          have := _root_.rpow_one_add_le_one_add_mul_self (s := -(k : ℝ)⁻¹) (by linarith) hβ.le h
          rw [← sub_eq_add_neg] at this; linarith
      have q := Real.rpow_pos_of_pos k0 β
      rw [e]; nlinarith
    have qq : (k : ℝ) ^ β * (k : ℝ)⁻¹ / ((k : ℝ) ^ α * (k : ℝ) ^ α) = (k : ℝ) ^ (β - 2 * α) * (k : ℝ)⁻¹ := by
      have : (k : ℝ) ^ (β - 2 * α) * ((k : ℝ) ^ α * (k : ℝ) ^ α) = (k : ℝ) ^ β := by rw [← Real.rpow_add k0, ← Real.rpow_add k0]; congr 1; ring
      rw [← this]; field_simp
    have m0 : 0 ≤ min 1 β := le_min zero_le_one hβ.le
    calc min 1 β * ((k : ℝ) ^ 2)⁻¹ ≤ min 1 β * ((k : ℝ) ^ (β - 2 * α) * (k : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ m0
          have o : (1:ℝ) ≤ (k : ℝ) ^ (β - 2 * α) := Real.one_le_rpow k1 hγ
          have i0 := inv_pos.2 k0
          calc _ = (k : ℝ)⁻¹ * (k : ℝ)⁻¹ := by rw [sq, mul_inv]
            _ ≤ 1 * (k : ℝ)⁻¹ := by gcongr; exact inv_le_one_of_one_le₀ k1
            _ ≤ _ := by gcongr
      _ = min 1 β * ((k : ℝ) ^ β * (k : ℝ)⁻¹) / ((k : ℝ) ^ α * (k : ℝ) ^ α) := by rw [← qq]; ring
      _ ≤ ((k : ℝ) ^ β - ((k : ℝ) - 1) ^ β) / ((k : ℝ) ^ α * (k : ℝ) ^ α) := by gcongr
      _ = _ := by ring

end Light
