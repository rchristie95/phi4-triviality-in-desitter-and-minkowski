import FixedCoupling.RgSob4

/-!
Remarks of `notes/t2_t4_norms.md`, Section 4, and a check of the definitions used in `RgSob` to `RgSob7`.

* `sob_nbd_iff`: `sob_nbd k b` is the union of the blocks at sup distance at most `k` from `b` on the torus, as in the
  definition of `b^□` (`k = 15`) and `b^(□,1)` (`k = 16`) in the note.
* `sob_lemma5_one`: Lemma 5 is false for `R = 1` (a linear function that vanishes at the site).
* `sob_G_const`: for a constant field `log G_+(X) = L⁻² log G_j(X)` in dimension 4, if `ℓ₊ = ℓ/L`. So nothing like Lemma 6 (a)
  holds for `G`.

No difference from the note, except that the first two hold in every dimension.
-/

open scoped NNReal ENNReal
open Finset

namespace Rg

section def_check
variable {d L N j : ℕ} [NeZero L]

/-- The neighbourhood is the union of the blocks `b'` at distance at most `k`; `m` accounts for the torus. -/
theorem sob_nbd_iff (hj : j ≤ N) (k : ℕ) (b : sob_Blk d L N j) (x : norm_Site d (L ^ N)) :
    x ∈ sob_nbd k b ↔ ∃ b' : sob_Blk d L N j, x ∈ sob_blk b' ∧
      ∃ m : Fin d → ℤ, ∀ i, |((b' i : ℕ) : ℤ) + (L ^ (N - j) : ℕ) * m i - ((b i : ℕ) : ℤ)| ≤ k := by
  obtain ⟨R, hR⟩ : ∃ R, R = L ^ j := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = L ^ (N - j) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact pow_pos (NeZero.pos L) j
  have hRz : (0 : ℤ) < R := by exact_mod_cast hR0
  have hM : L ^ N = R * Q := by rw [hR, hQ, ← pow_add]; congr 1; omega
  have hMz : ((L ^ N : ℕ) : ℤ) = R * Q := by rw [hM]; push_cast; rfl
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨t, ht⟩ := sob_pi_eq_iff.1 (sob_pi_lift (sob_pi (L ^ N) n))
    have hlt : ∀ i, ((sob_pi (L ^ N) n) i).val / L ^ j < L ^ (N - j) := fun i => by
      rw [Nat.div_lt_iff_lt_mul (by rw [← hR]; exact hR0), ← pow_add, show N - j + j = N by omega]
      exact ZMod.val_lt _
    refine ⟨fun i => ⟨_, hlt i⟩, (sob_mem_blk hj).2 fun i => rfl, fun i => -t i, fun i => ?_⟩
    have h1 := hn i
    have h2 := congrFun ht i
    simp only [sob_lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hMz] at h2
    set v := ((sob_pi (L ^ N) n) i).val with hv
    simp only [sob_sh, sob_co, ← hR] at h1
    simp only [← hR, ← hQ]
    have h3 : R * (v / R) ≤ v := Nat.mul_div_le v R
    have h4 : v < R * (v / R) + R := by have := Nat.lt_mul_div_succ v hR0; rwa [Nat.mul_succ] at this
    zify at h3 h4
    push_cast at h1 ⊢
    set w : ℤ := (v : ℤ) / R with hw
    set β : ℤ := ((b i : ℕ) : ℤ) with hβ
    have h5 : (R : ℤ) * (w + Q * (-t i) - β) < R * (k + 1) := by nlinarith [h1.1, h1.2]
    have h6 : (R : ℤ) * (-(k + 1)) < R * (w + Q * (-t i) - β) := by nlinarith [h1.1, h1.2]
    have h7 := lt_of_mul_lt_mul_left h5 hRz.le
    have h8 := lt_of_mul_lt_mul_left h6 hRz.le
    rw [abs_le]; constructor <;> linarith
  · rintro ⟨b', hx, m, hm⟩
    refine ⟨sob_lift x + ((L ^ N : ℕ) : ℤ) • m, fun i => ?_, by rw [sob_pi_eq_iff.2 ⟨m, rfl⟩, sob_pi_lift]⟩
    have h1 := (sob_mem_blk hj).1 hx i
    have h2 := abs_le.1 (hm i)
    rw [← hR] at h1
    have h3 : R * (b' i : ℕ) ≤ (x i).val := by rw [← h1]; exact Nat.mul_div_le _ R
    have h4 : (x i).val < R * (b' i : ℕ) + R := by
      have := Nat.lt_mul_div_succ (x i).val hR0; rwa [Nat.mul_succ, h1] at this
    zify at h3 h4
    simp only [sob_sh, sob_co, sob_lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hMz, ← hR]
    have h5 : ((L ^ (N - j) : ℕ) : ℤ) = (Q : ℤ) := by rw [hQ]
    simp only [h5] at h2
    have h6 := mul_le_mul_of_nonneg_left h2.1 hRz.le
    have h7 := mul_le_mul_of_nonneg_left h2.2 hRz.le
    push_cast
    constructor <;> nlinarith

end def_check

/-- **Lemma 5 is false for `R = 1`.** -/
theorem sob_lemma5_one {d M : ℕ} [NeZero M] (P : ℕ) {k : ℕ} (hk : 1 ≤ k) (hM : 2 * k + 1 ≤ M) (a : Fin d → ℤ) (i : Fin d)
    {h : ℝ≥0} (hh : h ≠ 0) {q : ℝ} (hq : 1 ≤ q) (C : ℝ) : ∃ φ : norm_Site d M → ℝ,
      C * (sob_Lq (sob_bl a 1) h q φ + norm_PhiA h (1 : ℕ) P (sob_nb M a 1 k) (sob_ch (sob_sh a 1 k)) φ)
        < norm_PhiY h (1 : ℕ) P (sob_nb M a 1 k) φ := by
  set ch := (sob_ch (sob_sh a 1 k) : norm_Site d M → Fin d → ℝ) with hch
  have hh' : (0 : ℝ) < h := by positivity
  have hwin : ∀ n : Fin d → ℤ, (∀ i, a i - k ≤ n i ∧ n i ≤ a i + k) → ∀ i, ch (sob_pi M n) i = n i := fun n hn i => by
    have h1 := hn i
    have h2 : ((2 * k + 1 : ℕ) : ℤ) ≤ M := by exact_mod_cast hM
    push_cast at h2
    refine sob_ch_pi i ?_ ?_ <;> simp only [sob_sh] <;> push_cast <;> linarith
  refine ⟨fun x => ch x i - a i, ?_⟩
  set φ : norm_Site d M → ℝ := fun x => ch x i - a i with hφ
  have h1 : norm_PhiA h (1 : ℕ) P (sob_nb M a 1 k) ch φ = 0 := by
    refine le_antisymm ?_ (apply_nonneg _ _)
    have hmem : (-φ) ∈ norm_aff (sob_nb M a 1 k) ch := by
      refine ⟨a i, fun j => if j = i then -1 else 0, fun x _ => ?_⟩
      simp [hφ, ite_mul]; ring
    have := norm_inf_le_add (norm_Phi h (1 : ℕ) P) _ φ hmem
    rwa [add_neg_cancel, map_zero] at this
  have h2 : sob_Lq (sob_bl a 1) h q φ = 0 := by
    have h3 : ∀ x ∈ (sob_bl a 1 : Finset (norm_Site d M)), |φ x / h| ^ q = 0 := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := sob_mem_bl.1 hx
      have h4 := hn i
      push_cast at h4
      have h5 : φ (sob_pi M n) = 0 := by
        simp only [hφ]
        rw [hwin n (fun i => by have := hn i; push_cast at this; constructor <;> omega) i]
        have : n i = a i := by omega
        rw [this, sub_self]
      rw [h5, zero_div, abs_zero, Real.zero_rpow (by linarith)]
    rw [sob_Lq, Finset.sum_congr rfl h3]
    simp only [Finset.sum_const_zero, zero_div]
    exact Real.zero_rpow (by have : (0:ℝ) < 1 / q := by positivity
                             exact this.ne')
  rw [h1, h2, add_zero, mul_zero]
  have hn : ∀ i', a i' - k ≤ (a + Pi.single i 1 : Fin d → ℤ) i' ∧ (a + Pi.single i 1 : Fin d → ℤ) i' ≤ a i' + k := fun i' => by
    rw [Pi.add_apply, Pi.single_apply]; split_ifs <;> constructor <;> omega
  have h3 := norm_abs_le_PhiY (R := (1 : ℕ)) hh P (Y := sob_nb M a 1 k) φ (x := sob_pi M (a + Pi.single i 1))
    ⟨_, fun i' => by have := hn i'; simp only [sob_sh]; push_cast; constructor <;> linarith, rfl⟩
  have h4 : φ (sob_pi M (a + Pi.single i 1)) = 1 := by
    simp only [hφ]; rw [hwin _ hn]; simp
  rw [h4, abs_one] at h3
  by_contra hc
  push Not at hc
  nlinarith

/-- The norm of a constant field. -/
theorem sob_PhiY_const {d M : ℕ} [NeZero M] {l : ℝ≥0} (hl : l ≠ 0) (R : ℝ≥0) (P : ℕ) {Y : Set (norm_Site d M)} (hY : Y.Nonempty)
    (t : ℝ) : norm_PhiY l R P Y (fun _ => t) = |t| / l := by
  have hl' : (0 : ℝ) < l := by positivity
  refine le_antisymm ?_ ?_
  · refine (norm_inf_le _ _ _).trans ((sob_Phi_iff hl _ (by positivity)).2 fun u _ n => ?_)
    match u with
    | [] => simp [sob_D]; field_simp; exact le_rfl
    | e :: u => rw [sob_D_const]; simp; positivity
  · obtain ⟨x, hx⟩ := hY
    rw [div_le_iff₀' hl']
    exact norm_abs_le_PhiY hl P (fun _ => t) hx

/-- **Remark after Lemma 6**: for a constant field `log G` falls by the factor `L⁻²`. -/
theorem sob_G_const {L N j : ℕ} [NeZero L] (hj : j + 1 ≤ N) (P k : ℕ) {l lp : ℝ≥0} (hl : l ≠ 0) (hlp : (lp : ℝ) = l / L)
    (X : Finset (sob_Blk 4 L N (j + 1))) (t : ℝ) :
    Real.log (norm_G lp (L ^ (j + 1) : ℕ) P (sob_nbd k) X fun _ _ => t)
      = ((L : ℝ) ^ 2)⁻¹ * Real.log (norm_G l (L ^ j : ℕ) P (sob_nbd k) (X.biUnion sob_sub) fun _ _ => t) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hl' : (0 : ℝ) < l := by positivity
  have hlp0 : lp ≠ 0 := by
    intro h0
    have : (0 : ℝ) < lp := by rw [hlp]; positivity
    rw [h0] at this; simp at this
  have hne : ∀ {i : ℕ} (b : sob_Blk 4 L N i), (sob_nbd k b : Set (norm_Site 4 (L ^ N))).Nonempty := fun {i} b => by
    have h1 : 0 < L ^ i := pow_pos (NeZero.pos L) i
    refine ⟨_, sob_co b, fun m => ?_, rfl⟩
    simp only [sob_sh]
    have h2 : (0 : ℤ) < (L ^ i : ℕ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    constructor <;> nlinarith [Int.natCast_nonneg k]
  have e1 : ∀ b : sob_Blk 4 L N j, norm_PhiY l (L ^ j : ℕ) P (sob_nbd k b) (fun _ => t) = |t| / l := fun b =>
    sob_PhiY_const hl _ P (hne b) t
  have e2 : ∀ b : sob_Blk 4 L N (j + 1), norm_PhiY lp (L ^ (j + 1) : ℕ) P (sob_nbd k b) (fun _ => t) = |t| / lp := fun b =>
    sob_PhiY_const hlp0 _ P (hne b) t
  have hcard : ((X.biUnion sob_sub).card : ℝ) = X.card * (L : ℝ) ^ 4 := by
    rw [Finset.card_biUnion fun B _ B' _ h => sob_sub_disj h, Finset.sum_congr rfl fun B _ => sob_sub_card hj B]
    simp
  rw [norm_G, norm_G, Real.log_exp, Real.log_exp]
  simp only [e1, e2, Finset.sum_const, nsmul_eq_mul]
  rw [hcard, hlp]; field_simp

end Rg
