import FixedCoupling.RgLsB7
import FixedCoupling.RgLsB9
/-!
Package S4b (second half), part 10, **Lemmas 12 and 15**: the representation `lsB_Rp` behind (J1) and (J2), and its proof for the sum of a family of
even polymer polynomials of degree `≤ 66` (`lsB_famJ`).
-/
open Finset
open scoped ContDiff NNReal
namespace Rg

/-- What (J1), (J2) need, for one function; it is additive in `Q`. -/
structure lsB_Rp (P : ℕ) (S : ℝ) {M : ℕ} [NeZero M] (ω0 : norm_Site 4 M → ℝ) (A : ℝ) (U : Set (norm_Site 4 M → ℝ)) (Q : (norm_Site 4 M → ℝ) → ℝ)
    (k : ∀ i : Fin 33, norm_Site 4 M → (Fin (2 * i + 1) → norm_Site 4 M) → ℝ) : Prop where
  sm : ContDiff ℝ ∞ Q
  ev : ∀ χ, Q (-χ) = Q χ
  k0 : ∀ i x y, 0 ≤ k i x y
  k3 : ∀ (i : Fin 33) x (j : Fin (2 * i + 1)), ∑ y, k i x y * Real.exp (cov_len (y j - x) / (100 * S)) ≤ A
  k4 : ∀ (i : Fin 33) (j : Fin (2 * i + 1)) z, ∑ x, ∑ y, (if y j = z then k i x y * Real.exp (cov_len (z - x) / (100 * S)) else 0) ≤ A
  rep : ∀ f H, lsB_Sd P S f H → ∃ c : ∀ i : Fin 33, (Fin (2 * i + 1) → lsB_Di P) → (Fin (2 * i + 1) → norm_Site 4 M) → ℝ,
    (∀ χ, fderiv ℝ Q χ f = ∑ i, ∑ β, ∑ y, c i β y * ∏ l, (S ^ ((β l).1 : ℕ) * norm_diffs (β l).2 χ (y l))) ∧
    ∀ i β y, |c i β y| ≤ S ^ (2 * (i : ℕ)) * ∑ x, ω0 x * H x * k i x y
  J2 : ∀ χ ∈ U, ∀ f H f' H', lsB_Sd P S f H → lsB_Sd P S f' H' → |iteratedFDeriv ℝ 2 Q χ ![f, f']| ≤ A * ∑ x, ω0 x * H x * H' x

lemma lsB_fd_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {F : ι → E → ℝ} {χ : E} (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (F i) χ) (f : E) :
    fderiv ℝ (fun x => ∑ i ∈ s, F i x) χ f = ∑ i ∈ s, fderiv ℝ (F i) χ f := by
  have := congrArg (fun T => T ![f]) (lsB_iter_sum 1 s h)
  simp only [iteratedFDeriv_one_apply] at this
  simpa [iteratedFDeriv_one_apply] using this

/-- Vanishing of `D^w e` far from the support of `e`. -/
lemma lsB_D_far {L N j : ℕ} [NeZero L] (hj : j ≤ N) {P K R : ℕ} {Y : Finset (st_Blk L N j)} {e : norm_Site 4 (L ^ N) → ℝ} {y : norm_Site 4 (L ^ N)}
    (he : ∀ z, e z ≠ 0 → cov_len (y - z) ≤ R * L ^ j) (hy : ¬ lsB_N (K + 8 * P + R) Y y) {q : ℕ} (hq : q ≤ P) (w : Fin q → Fin 4 × Bool) {x} (hx : lsB_N K Y x) :
    norm_diffs w e x = 0 := by
  by_contra h
  rw [mom_diffs_eq] at h
  obtain ⟨k, hk, hu⟩ := mom_D_supp _ _ _ h
  have hl : 1 ≤ L ^ j := Nat.one_le_pow _ _ (NeZero.pos L)
  have h1 : cov_len (x + mom_pr (L ^ N) (mom_sh (List.ofFn w)) - mom_pr (L ^ N) k - x) ≤ 8 * P * L ^ j := by
    have e1 : x + mom_pr (L ^ N) (mom_sh (List.ofFn w)) - mom_pr (L ^ N) k - x = mom_pr (L ^ N) (mom_sh (List.ofFn w) - k) := by rw [map_sub]; abel
    rw [e1]
    refine (lsB_len_pr (2 * P) _ fun i => ?_).trans (by nlinarith)
    have a1 := lsB_sh_le (List.ofFn w) i
    have a2 := hk i
    rw [List.length_ofFn] at a1 a2
    have : (q:ℤ) ≤ P := by exact_mod_cast hq
    rw [Pi.sub_apply]; push_cast
    exact (abs_sub _ _).trans (by linarith)
  exact hy (lsB_N_add hj (lsB_N_add hj hx h1) (he _ hu))

set_option maxHeartbeats 1000000 in
theorem lsB_famJ (P : ℕ) {L : ℕ} [NeZero L] (hL : 2 ≤ L) : ∃ A : ℝ, 0 < A ∧ ∀ (N j : ℕ), j ≤ N → ∀ (U : Set (norm_Site 4 (L ^ N) → ℝ)), IsOpen U → 0 ∈ U →
    ∀ (F : Finset (st_Blk L N j) → (norm_Site 4 (L ^ N) → ℝ) → ℝ) (h b : ℝ), 0 < h → 0 ≤ b → 1 ≤ h * (L:ℝ) ^ j → (∀ Y, ¬ Conn (st_G L N j) Y → F Y = 0) →
    (∀ Y, norm_Dep (F Y) (norm_nbU (st_nb 1) Y)) → (∀ Y, mom_pol 67 (F Y)) → (∀ Y χ, F Y (-χ) = F Y χ) →
    (∀ Y, ∀ χ ∈ U, norm_T (norm_Phi h.toNNReal ((L ^ j : ℕ) : ℝ≥0) P) (F Y) χ ≤ ENNReal.ofReal (b * (1 / 10) ^ (5 * Y.card))) →
    ∀ ω0 : norm_Site 4 (L ^ N) → ℝ, (∀ x, b / (((L:ℝ) ^ j) ^ 4 * h ^ 2) ≤ ω0 x) →
    ∃ k, lsB_Rp P ((L:ℝ) ^ j) ω0 A U (fun χ => ∑ Y, F Y χ) k := by
  classical
  obtain ⟨A2, A20, h2⟩ := lsB_fam2 P
  obtain ⟨C, C1, hrep⟩ := lsB_rep P hL
  set K : ℕ := 20 * P + 1 with hK
  set K2 : ℕ := K + 8 * P + ⌈C⌉₊ with hK2
  obtain ⟨mm, hmm⟩ : ∃ m : ℕ, m = 65 := ⟨_, rfl⟩
  obtain ⟨A1, A10, hks⟩ := lsB_k_sums K2 mm
  set w0 : ℝ := 66 * (4 ^ P * C) ^ mm * 4 ^ P * Real.exp ((K + 1) / 25) with hw0
  have w00 : 0 < w0 := by positivity
  refine ⟨A1 * w0 + A2, by positivity, fun N j hj U hU hU0 F h b h0 b0 hhS hsupp hdep hpol hev hT ω0 hω => ?_⟩
  have S0 := lsB_S_pos L j
  obtain ⟨E, hE1, hE2, hE3⟩ := hrep (L ^ N) j (Nat.pow_le_pow_right (by omega) hj)
  set S : ℝ := (L:ℝ) ^ j with hS
  have ω00 : ∀ x, 0 ≤ ω0 x := fun x => le_trans (by positivity) (hω x)
  set W : ℕ → ℝ := fun k => w0 * Real.exp (k / 25) * (1 / 10) ^ (5 * k) with hW
  have W0 : ∀ k, 0 ≤ W k := fun k => by positivity
  have hsm : ∀ Y, ContDiff ℝ ∞ (F Y) := fun Y => (hpol Y).1
  have hi65 : ∀ i : Fin 33, 2 * (i:ℕ) + 1 ≤ mm := fun i => by omega
  have hfac0 : ∀ n : ℕ, (n.factorial : ℝ)⁻¹ * ((n + 1).factorial : ℝ) = n + 1 := fun n => by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]; push_cast; rfl
  refine ⟨fun i => lsB_k j K2 W (2 * i + 1), ⟨ContDiff.sum fun Y _ => hsm Y, fun χ => sum_congr rfl fun Y _ => hev Y χ, fun i x y => lsB_k_nonneg W0 _ _ _, fun i x l => ?_, fun i l z => ?_, fun f H hf => ?_, fun χ hχ f H f' H' hf hf' => ?_⟩⟩
  · exact ((hks L N j hj w0 W w00.le W0 (fun k => le_rfl) _ (by omega) (hi65 i)).1 x l).trans (by linarith)
  · exact ((hks L N j hj w0 W w00.le W0 (fun k => le_rfl) _ (by omega) (hi65 i)).2 l z).trans (by linarith)
  · refine ⟨fun i β y => ∑ Y, ((2 * (i:ℕ) + 1).factorial : ℝ)⁻¹ * lsB_M (F Y) (2 * i + 1) f fun l => E (β l) (y l), fun χ => ?_, fun i β y => ?_⟩
    · rw [lsB_fd_sum _ (fun Y _ => (hsm Y).contDiffAt)]
      have e1 : χ = ∑ r : lsB_Di P × norm_Site 4 (L ^ N), (S ^ (r.1.1 : ℕ) * norm_diffs r.1.2 χ r.2) • E r.1 r.2 := by
        funext x
        rw [Finset.sum_apply, ← univ_product_univ, sum_product]
        exact hE1 χ x
      have e2 : ∀ (Y) (n : ℕ), (lsB_M (F Y) n f fun _ => χ) = ∑ β : Fin n → lsB_Di P, ∑ y : Fin n → norm_Site 4 (L ^ N),
          (∏ l, (S ^ ((β l).1 : ℕ) * norm_diffs (β l).2 χ (y l))) * lsB_M (F Y) n f fun l => E (β l) (y l) := fun Y n => by
        conv_lhs => rw [e1]
        rw [lsB_expand, lsB_pairs]
      rw [sum_congr rfl fun Y _ => lsB_taylor (hpol Y) (hev Y) χ f, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [e2, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun β _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun Y _ => by ring
    · suffices gen : ∀ n : ℕ, n = 2 * (i:ℕ) + 1 → ∀ (β : Fin n → lsB_Di P) (y : Fin n → norm_Site 4 (L ^ N)), |∑ Y, ((n.factorial : ℝ))⁻¹ * lsB_M (F Y) n f fun l => E (β l) (y l)| ≤
          S ^ (2 * (i:ℕ)) * ∑ x, ω0 x * H x * lsB_k j K2 W n x y from gen _ rfl β y
      clear β y
      intro n hn β y
      have hnm : n ≤ mm := hn ▸ hi65 i
      have hterm : ∀ Y, |((n.factorial : ℝ))⁻¹ * lsB_M (F Y) n f fun l => E (β l) (y l)| ≤
          (S ^ 4)⁻¹ * ∑ x, if lsB_N 0 Y x then (if Conn (st_G L N j) Y ∧ ∀ l, lsB_N K2 Y (y l) then S ^ (2 * (i:ℕ)) * S ^ 4 * (ω0 x * H x) * (((S ^ 4) ^ n)⁻¹ * W Y.card) else 0) else 0 := fun Y => by
        have hbY : 0 ≤ b * (1 / 10) ^ (5 * Y.card) := by positivity
        by_cases hY : Conn (st_G L N j) Y
        · have hne : Y.Nonempty := by obtain ⟨⟨b, hb⟩⟩ := hY.nonempty; exact ⟨b, hb⟩
          refine lsB_avg hj hne _ (fun x => ?_) fun x hx => ?_
          · have := hf.nonneg x; have := ω00 x; have := W0 Y.card
            split_ifs <;> positivity
          have H0 := hf.nonneg x
          set e := Real.exp ((K + Y.card + 1) / 25) with he
          set Mv : Fin n → ℝ := fun l => if lsB_N K2 Y (y l) then C * (S ^ 4)⁻¹ else 0 with hMv
          have hMv0 : ∀ l, 0 ≤ Mv l := fun l => by simp only [hMv]; split_ifs <;> positivity
          have hder := lsB_der hj P hU (hsm Y).contDiffOn (hdep Y) hU0 h0 hbY (hT Y 0 hU0) (Fin.snoc (fun l => E (β l) (y l)) f : Fin (n + 1) → _) (Fin.snoc Mv (e * H x) : Fin (n + 1) → ℝ)
            (fun l => by
              refine Fin.lastCases ?_ (fun l => ?_) l
              · rw [Fin.snoc_last]; positivity
              · rw [Fin.snoc_castSucc]; exact hMv0 l)
            (fun l => by
              refine Fin.lastCases ?_ (fun l => ?_) l
              · simp only [Fin.snoc_last]; exact hf.near hj hY hx
              · simp only [Fin.snoc_castSucc]
                intro q hq w x' hx'
                simp only [hMv]
                split_ifs with hc
                · have := hE2 (β l) (y l) (List.ofFn w) (by rw [List.length_ofFn]; exact hq) x'
                  rwa [List.length_ofFn, ← mom_diffs_eq] at this
                · rw [lsB_D_far hj (R := ⌈C⌉₊) (fun z hz => ?_) hc hq w hx']; · simp
                  by_contra hcon
                  push Not at hcon
                  refine hz (hE3 _ _ _ (lt_of_le_of_lt ?_ (Nat.cast_lt.2 hcon)))
                  push_cast
                  exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) S0.le)
          rw [← lsB_M_apply, Fin.prod_univ_castSucc] at hder
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hder
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (n.factorial : ℝ)⁻¹)]
          have hfac := hfac0 n
          by_cases hall : ∀ l, lsB_N K2 Y (y l)
          · rw [ite_eq_left ⟨hY, hall⟩]
            have hp : ∏ l : Fin n, 4 ^ P * (Mv l / h) = (4 ^ P * C) ^ n * ((S ^ 4) ^ n)⁻¹ * (h ^ n)⁻¹ := by
              simp only [hMv, hall, ite_true]
              rw [prod_const, card_univ, Fintype.card_fin, show 4 ^ P * (C * (S ^ 4)⁻¹ / h) = (4 ^ P * C) * (S ^ 4)⁻¹ * h⁻¹ by ring, mul_pow, mul_pow, inv_pow, inv_pow]
            rw [hp] at hder
            have h66 : n + 1 ≤ 66 := by omega
            have hn66 : ((n:ℝ) + 1) ≤ 66 := by exact_mod_cast h66
            have hC4 : (1:ℝ) ≤ 4 ^ P * C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) C1
            have hCn : (4 ^ P * C) ^ n ≤ (4 ^ P * C) ^ mm := pow_le_pow_right₀ hC4 hnm
            have hhb : b * ((h ^ n)⁻¹ * h⁻¹) ≤ S ^ (2 * (i:ℕ)) * S ^ 4 * ω0 x := by
              have a1 : (h ^ (2 * (i:ℕ)))⁻¹ ≤ S ^ (2 * (i:ℕ)) := by
                rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm, ← mul_pow]; exact one_le_pow₀ hhS
              have a2 : b * (h ^ 2)⁻¹ ≤ S ^ 4 * ω0 x := by
                have := hω x
                rw [div_le_iff₀ (by positivity)] at this
                rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
              calc _ = (h ^ (2 * (i:ℕ)))⁻¹ * (b * (h ^ 2)⁻¹) := by rw [hn, pow_succ]; field_simp
                _ ≤ S ^ (2 * (i:ℕ)) * (S ^ 4 * ω0 x) := by gcongr
                _ = _ := by ring
            have hexp : e = Real.exp ((K + 1) / 25) * Real.exp (Y.card / 25) := by rw [he, ← Real.exp_add]; congr 1; ring
            calc _ ≤ (n.factorial : ℝ)⁻¹ * (((n + 1).factorial : ℝ) * (b * (1 / 10) ^ (5 * Y.card)) * ((4 ^ P * C) ^ n * ((S ^ 4) ^ n)⁻¹ * (h ^ n)⁻¹ * (4 ^ P * (e * H x / h)))) :=
                  mul_le_mul_of_nonneg_left hder (by positivity)
              _ = ((n.factorial : ℝ)⁻¹ * ((n + 1).factorial : ℝ)) * (4 ^ P * C) ^ n * (b * ((h ^ n)⁻¹ * h⁻¹)) * (4 ^ P * e * H x * ((S ^ 4) ^ n)⁻¹ * (1 / 10) ^ (5 * Y.card)) := by ring
              _ ≤ 66 * (4 ^ P * C) ^ mm * (S ^ (2 * (i:ℕ)) * S ^ 4 * ω0 x) * (4 ^ P * e * H x * ((S ^ 4) ^ n)⁻¹ * (1 / 10) ^ (5 * Y.card)) := by
                  rw [hfac]; have := ω00 x; gcongr
              _ = _ := by simp only [hW, hw0]; rw [hexp]; ring
          · have hz : ∏ l : Fin n, 4 ^ P * (Mv l / h) = 0 := by
              push Not at hall
              obtain ⟨l, hl⟩ := hall
              exact prod_eq_zero (mem_univ l) (by simp only [hMv]; rw [ite_eq_right hl]; simp)
            rw [hz, zero_mul, mul_zero] at hder
            rw [ite_eq_right (fun q => hall q.2), le_antisymm hder (abs_nonneg _), mul_zero]
        · have : lsB_M (F Y) n f (fun l => E (β l) (y l)) = 0 := by
            rw [lsB_M_apply, hsupp Y hY, show (0 : (norm_Site 4 (L ^ N) → ℝ) → ℝ) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]; simp
          rw [this]; simp [hY]
      have hL1 := (abs_sum_le_sum_abs (fun Y => ((n.factorial : ℝ))⁻¹ * lsB_M (F Y) n f fun l => E (β l) (y l)) univ).trans (sum_le_sum fun Y _ => hterm Y)
      refine hL1.trans (le_of_eq ?_)
      rw [← mul_sum, sum_comm, mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [lsB_k, ← hS, mul_sum, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun Y _ => ?_
      by_cases a1 : lsB_N 0 Y x <;> by_cases a2 : Conn (st_G L N j) Y <;> by_cases a3 : ∀ l, lsB_N K2 Y (y l) <;> simp only [a1, a2, a3, true_and, and_true, and_false, false_and, ite_true, ite_false, mul_zero, implies_true]
      field_simp
  · refine ((h2 L N j hj U hU F h b h0 b0 hsupp hdep (fun Y => (hsm Y).contDiffOn) hT χ hχ f H hf).2 f' H' hf').trans ?_
    have a1 : ∑ x, b / (S ^ 4 * h ^ 2) * (H x * H' x) ≤ ∑ x, ω0 x * H x * H' x := sum_le_sum fun x _ => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hω x) (mul_nonneg (hf.nonneg x) (hf'.nonneg x))
    have a2 : 0 ≤ ∑ x, ω0 x * H x * H' x := sum_nonneg fun x _ => mul_nonneg (mul_nonneg (ω00 x) (hf.nonneg x)) (hf'.nonneg x)
    rw [← mul_sum] at a1
    calc _ = A2 * (b / (S ^ 4 * h ^ 2) * ∑ x, H x * H' x) := by ring
      _ ≤ A2 * ∑ x, ω0 x * H x * H' x := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_pos A10 w00).le a2]
end Rg
