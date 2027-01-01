import RealTime.WickWick

/-!
# Exponential series

The vectors `x = φ(ψ₁) ⋯ φ(ψₙ) Ω` are analytic for every field operator: `‖φ(ψ)^N x‖` grows so slowly (`Fast`) that `exp(i t φ(ψ)) x = ∑ (i t)^N φ(ψ)^N x / N!` for all `t` (`exp_lim`).
-/

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Real

namespace RealTime.Wick

open DSTriviality.Mink

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H} [CompleteSpace H] (F : Fock e)

/-- Partial sums of the exponential series of `i t φ(ψ)`. -/
noncomputable def ES (ψ : K) : ℕ → ℝ → fin e → fin e
  | 0, _, _ => 0
  | N + 1, t, x => ES ψ N t x + ((Complex.I * t) ^ N / N.factorial : ℂ) • (ph F ψ ^ N) x

/-- The remainder after the first `N` terms. -/
lemma ES_deriv (ψ : K) (N : ℕ) (x : fin e) (t : ℝ) : HasDerivAt (fun t => (ES F ψ (N + 1) t x : H)) (Complex.I • (ES F ψ N t (ph F ψ x) : H)) t := by
  induction N with
  | zero => simpa [ES] using hasDerivAt_const t (x : H)
  | succ N ih =>
    have a : HasDerivAt (fun t : ℝ => ((Complex.I * t) ^ (N + 1) / (N + 1).factorial : ℂ)) (Complex.I * ((Complex.I * t) ^ N / N.factorial)) t := by
      have b := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).pow (N + 1)).div_const ((N + 1).factorial : ℂ)
      refine b.congr_deriv ?_
      have n1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.succ_ne_zero
      have n2 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
      rw [Nat.factorial_succ]
      simp only [Nat.add_sub_cancel, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Nat.cast_mul]
      field_simp
    have c := ih.fun_add (a.smul_const ((ph F ψ ^ (N + 1)) x : H))
    refine c.congr_deriv ?_
    rw [ES, Submodule.coe_add, smul_add, Submodule.coe_smul, smul_smul, pow_succ (ph F ψ) N]
    rfl

/-- The remainder of the exponential series. -/
lemma ES_rem (ψ : K) (N : ℕ) (σ : ℝ) (hσ : |σ| ≤ 1) (x : fin e) {t : ℝ} (ht : 0 ≤ t) : ‖WG e ψ (σ * t) (x : H) - ES F ψ N (σ * t) x‖ ≤ t ^ N / N.factorial * ‖((ph F ψ ^ N) x : H)‖ := by
  induction N generalizing x t with
  | zero =>
    have : ‖WG e ψ (σ * t) (x : H)‖ ≤ ‖(x : H)‖ := Wey_le F _ _
    simpa [ES] using this
  | succ N ih =>
    have hs : ∀ s : ℝ, HasDerivAt (fun s => σ * s) σ s := fun s => by simpa using (hasDerivAt_id s).const_mul σ
    have d : ∀ s, HasDerivAt (fun s => WG e ψ (σ * s) (x : H) - ES F ψ (N + 1) (σ * s) x) (σ • (Complex.I • (WG e ψ (σ * s) (ph F ψ x : H) - ES F ψ N (σ * s) (ph F ψ x)))) s := fun s => by
      have a := HasDerivAt.scomp s ((WG_group F ψ).deriv_at (ph_deriv F ψ x) (σ * s)) (hs s)
      have b := HasDerivAt.scomp s (ES_deriv F ψ N x (σ * s)) (hs s)
      refine (a.sub b).congr_deriv ?_
      rw [map_smul, smul_sub, smul_sub]
    set C := ‖((ph F ψ ^ (N + 1)) x : H)‖ with hC
    have B : ∀ s, HasDerivAt (fun s : ℝ => s ^ (N + 1) / (N + 1).factorial * C) (s ^ N / N.factorial * C) s := fun s => by
      refine (((hasDerivAt_pow (N + 1) s).div_const _).mul_const C).congr_deriv ?_
      have n1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.succ_ne_zero
      have n2 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
      rw [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
      field_simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t) (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => (d s).hasDerivWithinAt) ?_ B (fun s hs => ?_)
      (Set.right_mem_Icc.2 ht)
    · have : ES F ψ (N + 1) 0 x = x := by
        have : ∀ M, ES F ψ (M + 1) 0 x = x := fun M => by
          induction M with
          | zero => simp [ES]
          | succ M ihM => rw [ES, ihM]; simp
        exact this N
      rw [mul_zero, this, (WG_group F ψ).zero, one_ap, sub_self, norm_zero]; simp
    · rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs]
      have := ih (ph F ψ x) hs.1
      rw [show (ph F ψ ^ N) (ph F ψ x) = (ph F ψ ^ (N + 1)) x by rw [pow_succ]; rfl] at this
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ).trans this

/-- `‖φ(ψ)^N x‖ r^N / N! → 0` for all `r`. -/
def Fast (ψ : K) (x : fin e) : Prop := ∀ r : ℝ, 0 ≤ r → Tendsto (fun N => r ^ N / N.factorial * ‖((ph F ψ ^ N) x : H)‖) atTop (𝓝 0)

/-- **The exponential series** converges to the Weyl operator. -/
theorem exp_lim {ψ : K} {x : fin e} (h : Fast F ψ x) (t : ℝ) : Tendsto (fun N => (ES F ψ N t x : H)) atTop (𝓝 (WG e ψ t (x : H))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) (h |t| (abs_nonneg t))
  rw [norm_sub_rev]
  have := ES_rem F ψ N (SignType.sign t : ℝ) (by rcases lt_trichotomy t 0 with h | h | h <;> simp [h]) x (abs_nonneg t)
  rwa [sign_mul_abs] at this

lemma ES_ph (ψ : K) (N : ℕ) (t : ℝ) (x : fin e) : ph F ψ (ES F ψ N t x) = ES F ψ N t (ph F ψ x) := by
  induction N with
  | zero => simp [ES]
  | succ N ih =>
    rw [ES, ES, map_add, ih, map_smul]
    congr 2
    change (ph F ψ * ph F ψ ^ N) x = (ph F ψ ^ N * ph F ψ) x
    rw [← pow_succ, ← pow_succ']

lemma Fast.add {ψ : K} {x y : fin e} (hx : Fast F ψ x) (hy : Fast F ψ y) : Fast F ψ (x + y) := fun r r0 => by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) (by simpa using (hx r r0).add (hy r r0))
  rw [map_add, Submodule.coe_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

lemma Fast.smul {ψ : K} {x : fin e} (c : ℂ) (hx : Fast F ψ x) : Fast F ψ (c • x) := fun r r0 => by
  refine (by simpa using (hx r r0).const_mul ‖c‖ : Tendsto _ _ _).congr fun N => ?_
  rw [map_smul, Submodule.coe_smul, norm_smul]; ring

lemma Fast.ph {ψ : K} {x : fin e} (hx : Fast F ψ x) : Fast F ψ (ph F ψ x) := fun r r0 => by
  have a := (hx (2 * r + 1) (by positivity)).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) a
  change _ ≤ (2 * r + 1) ^ (N + 1) / (N + 1).factorial * _
  rw [show (Wick.ph F ψ ^ N) (Wick.ph F ψ x) = (Wick.ph F ψ ^ (N + 1)) x by rw [pow_succ]; rfl]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.factorial_succ, Nat.cast_mul]
  have f : (0 : ℝ) < N.factorial := by positivity
  have k : r ^ N * ((N + 1 : ℕ) : ℝ) ≤ (2 * r + 1) ^ (N + 1) := by
    have b1 : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    calc r ^ N * ((N + 1 : ℕ) : ℝ) ≤ r ^ N * 2 ^ N := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = (2 * r) ^ N := by rw [mul_pow, mul_comm]
      _ ≤ (2 * r + 1) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ ≤ (2 * r + 1) ^ (N + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ N)
  calc r ^ N * (((N + 1 : ℕ) : ℝ) * N.factorial) = (r ^ N * ((N + 1 : ℕ) : ℝ)) * N.factorial := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right k f.le

/-! ### Products of fields applied to the vacuum -/

/-- `φ(ψ₁) ⋯ φ(ψₙ)`. -/
noncomputable def prK (L : List K) : Module.End ℂ (fin e) := (L.map fun ψ => ph F ψ).prod

lemma prK_symm (L : List K) (x y : fin e) : inner ℂ (prK F L x : H) (y : H) = inner ℂ (x : H) (prK F L.reverse y : H) := by
  induction L generalizing y with
  | nil => simp [prK]
  | cons ψ L ih =>
    have a : prK F (ψ :: L) x = ph F ψ (prK F L x) := by simp [prK]
    have b : prK F (ψ :: L).reverse y = prK F L.reverse (ph F ψ y) := by simp [prK]
    rw [a, b, ph_symm, ih]

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
lemma map_get {β : Type*} (L : List K) (f : K → β) : ((List.finRange L.length).map fun i => f (L.get i)) = L.map f := by
  rw [show (fun i => f (L.get i)) = f ∘ L.get from rfl, ← List.map_map, List.map_get_finRange]

lemma vevK_le (L : List K) : ‖inner ℂ (vac e : H) (prK F L (vac e) : H)‖ ≤ √(L.length.factorial : ℝ) * (L.map fun ψ => ‖ψ‖).prod := by
  have a := vev_le F (ι := Fin L.length) L.get (List.finRange L.length) (List.nodup_finRange _)
  unfold vev pr at a
  rw [map_get L (fun ψ => ph F ψ), List.length_finRange, map_get L (fun ψ => ‖ψ‖)] at a
  exact a

lemma prK_norm (L : List K) : ‖(prK F L (vac e) : H)‖ ^ 2 ≤ √((2 * L.length).factorial : ℝ) * ((L.map fun ψ => ‖ψ‖).prod) ^ 2 := by
  have a := vevK_le F (L.reverse ++ L)
  have b : prK F (L.reverse ++ L) (vac e) = prK F L.reverse (prK F L (vac e)) := by simp [prK]
  rw [b, ← prK_symm, inner_self_eq_norm_sq_to_K] at a
  have c : ((L.reverse ++ L).map fun ψ => ‖ψ‖).prod = ((L.map fun ψ => ‖ψ‖).prod) ^ 2 := by rw [List.map_append, List.prod_append, List.map_reverse, List.prod_reverse, sq]
  rw [c, List.length_append, List.length_reverse, ← two_mul] at a
  refine le_trans (le_of_eq ?_) a
  rw [norm_pow]; simp

lemma prK_fast (ψ : K) (L : List K) : Fast F ψ (prK F L (vac e)) := fun r r0 => by
  set m := L.length
  set P := (L.map fun ψ => ‖ψ‖).prod
  have P0 : 0 ≤ P := List.prod_nonneg (by simp)
  have b : ∀ N, (r ^ N / N.factorial * ‖((ph F ψ ^ N) (prK F L (vac e)) : H)‖) ^ 2 ≤ (4 ^ m * m.factorial * P ^ 2) * ((4 * ‖ψ‖ ^ 2 * r ^ 2) ^ N / N.factorial) := fun N => by
    have e1 : (ph F ψ ^ N) (prK F L (vac e)) = prK F (List.replicate N ψ ++ L) (vac e) := by simp [prK]
    have a := prK_norm F (List.replicate N ψ ++ L)
    rw [← e1, List.length_append, List.length_replicate, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate] at a
    have f1 : √((2 * (N + m)).factorial : ℝ) ≤ 2 ^ (N + m) * (N + m).factorial := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h1 : Nat.centralBinom (N + m) ≤ 4 ^ (N + m) := by
        have := Nat.choose_le_two_pow (2 * (N + m)) (N + m)
        rwa [pow_mul] at this
      have h2 : (2 * (N + m)).factorial = Nat.centralBinom (N + m) * ((N + m).factorial * (N + m).factorial) := by
        have := Nat.choose_mul_factorial_mul_factorial (show N + m ≤ 2 * (N + m) by omega)
        rw [show 2 * (N + m) - (N + m) = N + m by omega] at this
        rw [Nat.centralBinom, ← this]; ring
      have h3 : ((2 * (N + m)).factorial : ℝ) ≤ 4 ^ (N + m) * ((N + m).factorial * (N + m).factorial) := by
        rw [h2]; exact_mod_cast Nat.mul_le_mul_right _ h1
      refine h3.trans (le_of_eq ?_)
      rw [mul_pow, ← pow_mul, mul_comm (N + m) 2, pow_mul]; norm_num; ring
    have f2 : ((N + m).factorial : ℝ) ≤ 2 ^ (N + m) * (N.factorial * m.factorial) := by
      have h1 := Nat.choose_le_two_pow (N + m) N
      have h2 := Nat.choose_mul_factorial_mul_factorial (show N ≤ N + m by omega)
      rw [Nat.add_sub_cancel_left] at h2
      rw [← h2]; push_cast
      have : (((N + m).choose N : ℕ) : ℝ) ≤ 2 ^ (N + m) := by exact_mod_cast h1
      have p : (0 : ℝ) ≤ N.factorial * m.factorial := by positivity
      nlinarith
    have f3 : √((2 * (N + m)).factorial : ℝ) ≤ 4 ^ (N + m) * (N.factorial * m.factorial) := by
      refine f1.trans ((mul_le_mul_of_nonneg_left f2 (by positivity)).trans (le_of_eq ?_))
      rw [← mul_assoc, ← mul_pow]; norm_num
    have f : (0 : ℝ) < N.factorial := by positivity
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right f3 (by positivity))) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have l : Tendsto (fun N : ℕ => (4 ^ m * m.factorial * P ^ 2) * ((4 * ‖ψ‖ ^ 2 * r ^ 2) ^ N / N.factorial)) atTop (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (4 * ‖ψ‖ ^ 2 * r ^ 2)).const_mul (4 ^ m * m.factorial * P ^ 2)
    rwa [mul_zero] at this
  have s := squeeze_zero (fun N => sq_nonneg _) b l
  have := s.sqrt
  simp only [Real.sqrt_zero] at this
  refine this.congr fun N => Real.sqrt_sq (by positivity)

end RealTime.Wick
