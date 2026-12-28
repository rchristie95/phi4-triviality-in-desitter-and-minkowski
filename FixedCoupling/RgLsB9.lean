import FixedCoupling.RgLsB6
import FixedCoupling.RgLsB8
/-!
Package S4b (second half), part 9: first and second derivatives of the sum of a family of polymer functions in smooth directions (`lsB_fam2`):
it gives (J2) for the second derivative, and (J3).
-/
open Finset
open scoped ContDiff NNReal
namespace Rg

/-- `sh_SmDir` without the parameters. -/
structure lsB_Sd (P : ℕ) (S : ℝ) {M : ℕ} (f H : norm_Site 4 M → ℝ) : Prop where
  slow : ∀ x y, H x ≤ Real.exp (cov_len (x - y) / (100 * S)) * H y
  bd : ∀ n ≤ P, ∀ (w : Fin n → Fin 4 × Bool) (x : norm_Site 4 M), S ^ n * |norm_diffs w f x| ≤ H x
lemma lsB_Sd.nonneg {P : ℕ} {S : ℝ} {M : ℕ} {f H : norm_Site 4 M → ℝ} (h : lsB_Sd P S f H) (x) : 0 ≤ H x := by
  have := h.bd 0 (Nat.zero_le _) Fin.elim0 x
  rw [pow_zero, one_mul] at this
  exact (abs_nonneg _).trans this

variable {L N j : ℕ} [NeZero L]
lemma lsB_S_pos (L j : ℕ) [NeZero L] : (0:ℝ) < (L:ℝ) ^ j := pow_pos (by exact_mod_cast NeZero.pos L) j

lemma lsB_Sd.near {P K : ℕ} (hj : j ≤ N) {f H : norm_Site 4 (L ^ N) → ℝ} (h : lsB_Sd P ((L:ℝ) ^ j) f H) {Y : Finset (st_Blk L N j)} (hY : Conn (st_G L N j) Y)
    {x₀ : norm_Site 4 (L ^ N)} (hx : lsB_N 0 Y x₀) : ∀ q ≤ P, ∀ (w : Fin q → Fin 4 × Bool) x, lsB_N K Y x →
      ((L:ℝ) ^ j) ^ q * |norm_diffs w f x| ≤ Real.exp ((K + Y.card + 1) / 25) * H x₀ := fun q hq w x hx' =>
  (h.bd q hq w x).trans ((h.slow x x₀).trans (mul_le_mul_of_nonneg_right (lsB_expN hj hY hx hx') (h.nonneg _)))

open Classical in
lemma lsB_avg (hj : j ≤ N) {Y : Finset (st_Blk L N j)} (hY : Y.Nonempty) {a : ℝ} (g : norm_Site 4 (L ^ N) → ℝ) (hg : ∀ x, 0 ≤ g x) (h : ∀ x, lsB_N 0 Y x → a ≤ g x) :
    a ≤ (((L:ℝ) ^ j) ^ 4)⁻¹ * ∑ x, if lsB_N 0 Y x then g x else 0 := by
  obtain ⟨b, hb⟩ := hY
  have S0 := lsB_S_pos L j
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have h1 : ∑ x ∈ univ.filter (fun x : norm_Site 4 (L ^ N) => st_bk j x = b), a = a * ((L:ℝ) ^ j) ^ 4 := by
    rw [sum_const, lsB_fib hj, nsmul_eq_mul]; push_cast; ring
  rw [← h1, ← sum_filter]
  have h2 : (univ.filter fun x : norm_Site 4 (L ^ N) => st_bk j x = b) ⊆ univ.filter fun x => lsB_N 0 Y x := fun x hx =>
    mem_filter.2 ⟨mem_univ _, b, hb, (mem_filter.1 hx).2 ▸ bnd_mem_box.2 ⟨0, by simp, by simp⟩⟩
  exact (sum_le_sum fun x hx => h x (mem_filter.1 (h2 hx)).2).trans (sum_le_sum_of_subset_of_nonneg h2 fun x _ _ => hg x)

lemma lsB_iter_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (s : Finset ι) {F : ι → E → ℝ} {χ : E} (h : ∀ i ∈ s, ContDiffAt ℝ ∞ (F i) χ) :
    iteratedFDeriv ℝ n (fun x => ∑ i ∈ s, F i x) χ = ∑ i ∈ s, iteratedFDeriv ℝ n (F i) χ := by
  classical
  have hi : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; rw [iteratedFDeriv_fun_zero]
  | insert i s hi' ih =>
    simp only [sum_insert hi']
    rw [← ih fun j hj => h j (mem_insert_of_mem hj)]
    exact iteratedFDeriv_add_apply ((h i (mem_insert_self _ _)).of_le hi) ((ContDiffAt.sum fun j hj => h j (mem_insert_of_mem hj)).of_le hi)

/-- The two bounds. -/
theorem lsB_fam2 (P : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ (L N j : ℕ) [NeZero L], j ≤ N → ∀ (U : Set (norm_Site 4 (L ^ N) → ℝ)), IsOpen U →
    ∀ (F : Finset (st_Blk L N j) → (norm_Site 4 (L ^ N) → ℝ) → ℝ) (h b : ℝ), 0 < h → 0 ≤ b → (∀ Y, ¬ Conn (st_G L N j) Y → F Y = 0) →
    (∀ Y, norm_Dep (F Y) (norm_nbU (st_nb 1) Y)) → (∀ Y, ContDiffOn ℝ ∞ (F Y) U) →
    (∀ Y, ∀ χ ∈ U, norm_T (norm_Phi h.toNNReal ((L ^ j : ℕ) : ℝ≥0) P) (F Y) χ ≤ ENNReal.ofReal (b * (1 / 10) ^ (5 * Y.card))) →
    ∀ χ ∈ U, ∀ f H, lsB_Sd P ((L:ℝ) ^ j) f H →
      |fderiv ℝ (fun χ => ∑ Y, F Y χ) χ f| ≤ A * (b / (((L:ℝ) ^ j) ^ 4 * h)) * ∑ x, H x ∧
      ∀ f' H', lsB_Sd P ((L:ℝ) ^ j) f' H' → |iteratedFDeriv ℝ 2 (fun χ => ∑ Y, F Y χ) χ ![f, f']| ≤ A * (b / (((L:ℝ) ^ j) ^ 4 * h ^ 2)) * ∑ x, H x * H' x := by
  classical
  obtain ⟨C, C0, hC⟩ := lsB_num 0
  set K : ℕ := 20 * P + 1 with hK
  set D : ℝ := 2 * 16 ^ P * Real.exp (2 * (K + 1) / 25) * C with hD
  have D0 : 0 < D := by positivity
  refine ⟨2 * D, by positivity, fun L N j _ hj U hU F h b h0 b0 hsupp hdep hsm hT χ hχ f H hf => ?_⟩
  have S0 := lsB_S_pos L j
  set S : ℝ := (L:ℝ) ^ j with hS
  -- the general step
  have key : ∀ (G : Finset (st_Blk L N j) → ℝ) (g : norm_Site 4 (L ^ N) → ℝ) (d : ℝ), 0 ≤ d → (∀ x, 0 ≤ g x) → (∀ Y, ¬ Conn (st_G L N j) Y → G Y = 0) →
      (∀ Y, Conn (st_G L N j) Y → ∀ x, lsB_N 0 Y x → |G Y| ≤ d * (2 * 16 ^ P * Real.exp (2 * (K + Y.card + 1) / 25) * (1 / 10) ^ (5 * Y.card)) * g x) →
      |∑ Y, G Y| ≤ 2 * D * (d / S ^ 4) * ∑ x, g x := fun G g d d0 g0 hG hG' => by
    set v : ℕ → ℝ := fun k => 2 * 16 ^ P * Real.exp (2 * (K + k + 1) / 25) * (1 / 10) ^ (5 * k) with hv
    have v0 : ∀ k, 0 ≤ v k := fun k => by positivity
    have hvb : ∀ k, v k ≤ D * (1 / 12800) ^ k := fun k => by
      have a2 : Real.exp (2 * (K + k + 1) / 25) ≤ Real.exp (2 * (K + 1) / 25) * Real.exp (3 / 10 * k) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have := hC k
      rw [pow_zero, one_mul] at this
      calc v k ≤ 2 * 16 ^ P * (Real.exp (2 * (K + 1) / 25) * Real.exp (3 / 10 * k)) * (1 / 10) ^ (5 * k) := by simp only [hv]; gcongr
        _ = 2 * 16 ^ P * Real.exp (2 * (K + 1) / 25) * (Real.exp (3 / 10 * k) * (1 / 10) ^ (5 * k)) := by ring
        _ ≤ 2 * 16 ^ P * Real.exp (2 * (K + 1) / 25) * (C * (1 / 12800) ^ k) := by gcongr
        _ = _ := by rw [hD]; ring
    have h1 : ∀ Y, |G Y| ≤ (S ^ 4)⁻¹ * ∑ x, if Conn (st_G L N j) Y ∧ lsB_N 0 Y x then d * v Y.card * g x else 0 := fun Y => by
      by_cases hY : Conn (st_G L N j) Y
      · have hne : Y.Nonempty := by obtain ⟨⟨b, hb⟩⟩ := hY.nonempty; exact ⟨b, hb⟩
        simp only [hY, true_and]
        exact lsB_avg hj hne _ (fun x => by have := v0 Y.card; have := g0 x; positivity) (hG' Y hY)
      · simp [hG Y hY, hY]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun Y _ => h1 Y).trans ?_)
    rw [← mul_sum, sum_comm]
    have h2 : ∀ x, (∑ Y : Finset (st_Blk L N j), if Conn (st_G L N j) Y ∧ lsB_N 0 Y x then d * v Y.card * g x else 0) ≤ d * (2 * D) * g x := fun x => by
      rw [← sum_filter, ← sum_mul, ← mul_sum]
      have := lsB_animalN (j := j) 0 x v v0 D D0.le hvb
      norm_num at this
      have := g0 x
      gcongr
    calc _ ≤ (S ^ 4)⁻¹ * ∑ x, d * (2 * D) * g x := by gcongr with x _; exact h2 x
      _ = _ := by rw [← mul_sum]; field_simp
  have hat : ∀ Y, ContDiffAt ℝ ∞ (F Y) χ := fun Y => (hsm Y).contDiffAt (hU.mem_nhds hχ)
  have hz : ∀ Y, ¬ Conn (st_G L N j) Y → ∀ n v, iteratedFDeriv ℝ n (F Y) χ v = 0 := fun Y hY n v => by
    rw [hsupp Y hY, show (0 : (norm_Site 4 (L ^ N) → ℝ) → ℝ) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]; simp
  have hb : ∀ Y : Finset (st_Blk L N j), 0 ≤ b * (1 / 10) ^ (5 * Y.card) := fun Y => by positivity
  have he : ∀ k : ℕ, Real.exp ((K + k + 1) / 25) * Real.exp ((K + k + 1) / 25) = Real.exp (2 * (K + k + 1) / 25) := fun k => by rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_, fun f' H' hf' => ?_⟩
  · have e : fderiv ℝ (fun χ => ∑ Y, F Y χ) χ f = ∑ Y, iteratedFDeriv ℝ 1 (F Y) χ ![f] := by
      have := lsB_iter_sum 1 univ fun Y _ => hat Y
      have := congrArg (fun T => T ![f]) this
      simp only [iteratedFDeriv_one_apply] at this
      simpa [iteratedFDeriv_one_apply] using this
    rw [e, show b / (S ^ 4 * h) = (b / h) / S ^ 4 by field_simp]
    refine key _ H (b / h) (by positivity) hf.nonneg (fun Y hY => hz Y hY _ _) fun Y hY x hx => ?_
    have := lsB_der hj P hU (hsm Y) (hdep Y) hχ h0 (hb Y) (hT Y χ hχ) ![f] (fun _ => Real.exp ((K + Y.card + 1) / 25) * H x) (fun _ => by have := hf.nonneg x; positivity)
      fun i => by rw [Fin.fin_one_eq_zero i]; exact hf.near hj hY hx
    refine this.trans ?_
    have g0 := hf.nonneg x
    have e1 : Real.exp ((K + Y.card + 1) / 25) ≤ Real.exp (2 * (K + Y.card + 1) / 25) := Real.exp_le_exp.2 (by rw [div_le_div_iff_of_pos_right (by norm_num)]; nlinarith [(by positivity : (0:ℝ) ≤ K + Y.card + 1)])
    have e2 : (4:ℝ) ^ P ≤ 16 ^ P := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    simp only [univ_unique, prod_singleton, Nat.factorial_one, Nat.cast_one, one_mul]
    calc _ = b / h * (1 * 4 ^ P * Real.exp ((K + Y.card + 1) / 25) * (1 / 10) ^ (5 * Y.card)) * H x := by ring
      _ ≤ _ := by gcongr; norm_num
  · have e : iteratedFDeriv ℝ 2 (fun χ => ∑ Y, F Y χ) χ ![f, f'] = ∑ Y, iteratedFDeriv ℝ 2 (F Y) χ ![f, f'] := by
      rw [lsB_iter_sum 2 univ fun Y _ => hat Y]; simp
    rw [e, show b / (S ^ 4 * h ^ 2) = (b / h ^ 2) / S ^ 4 by field_simp]
    refine key _ (fun x => H x * H' x) (b / h ^ 2) (by positivity) (fun x => mul_nonneg (hf.nonneg x) (hf'.nonneg x)) (fun Y hY => hz Y hY _ _) fun Y hY x hx => ?_
    have := lsB_der hj P hU (hsm Y) (hdep Y) hχ h0 (hb Y) (hT Y χ hχ) ![f, f'] ![Real.exp ((K + Y.card + 1) / 25) * H x, Real.exp ((K + Y.card + 1) / 25) * H' x]
      (fun i => by have := hf.nonneg x; have := hf'.nonneg x; fin_cases i <;> simp <;> positivity)
      fun i => by fin_cases i; exacts [hf.near hj hY hx, hf'.near hj hY hx]
    refine this.trans (le_of_eq ?_)
    rw [Fin.prod_univ_two, ← he, show (16:ℝ) = 4 * 4 by norm_num, mul_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial_two, Nat.cast_ofNat]
    field_simp
end Rg
