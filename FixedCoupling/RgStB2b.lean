import FixedCoupling.RgStB2
/-!
# Package 2, part 2b: the contraction bound for `F_C[A;A']`, degree, dependence, vanishing outside the range
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

theorem stB_cs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (c : ℂ) : ContDiff ℝ ∞ (c • F) :=
  contDiff_const.mul hF
theorem stB_cr {E : Type*} (c : ℝ) (F : E → ℂ) : (c : ℂ) • F = c • F := by
  funext φ; simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]

section lap
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Matrix V V ℝ}

theorem stB_fam_T (hS : S.PosSemidef) {p : Seminorm ℝ (V → ℝ)} {θ : ℝ} (h0 : 0 < θ) (hi : Integrable (fun z => p z ^ 2) (mom_ga S))
    (hp : ∫ z, p z ^ 2 ∂(mom_ga S) ≤ θ) {A A' : (V → ℝ) → ℂ} (hA : mom_pol 5 A) (hA' : mom_pol 5 A') {t : ℝ} (t0 : 0 ≤ t) (t1 : t * θ ≤ 1) (φ) :
    norm_T p (stB_fam S A A' t) φ ≤ ENNReal.ofReal (Real.exp 48) * norm_T p A φ * norm_T p A' φ := by
  have e0 : |t / 2| = t / 2 := abs_of_nonneg (by linarith)
  have b1 : ∀ {B : (V → ℝ) → ℂ}, mom_pol 5 B → norm_T p (mom_eDl (-(t / 2)) S 10 B) φ ≤ ENNReal.ofReal (Real.exp 8) * norm_T p B φ := fun {B} hB => by
    refine (mom_eDl_T hS (k := 4) hB h0 hi hp φ _ 10).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
    rw [abs_neg, e0]; push_cast; nlinarith
  have c1 := stB_eDl_pol hS hA (-(t / 2)) 10
  have c2 := stB_eDl_pol hS hA' (-(t / 2)) 10
  have c3 : mom_pol 9 (mom_eDl (-(t / 2)) S 10 A * mom_eDl (-(t / 2)) S 10 A') := stA_mul (a := 4) (b := 4) le_rfl c1 c2
  refine (mom_eDl_T hS (k := 8) c3 h0 hi hp φ _ 10).trans ?_
  have d1 : ENNReal.ofReal (Real.exp (|t / 2| * ((8 : ℕ) ^ 2 * θ))) ≤ ENNReal.ofReal (Real.exp 32) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by rw [e0]; push_cast; nlinarith))
  calc _ ≤ ENNReal.ofReal (Real.exp 32) * ((ENNReal.ofReal (Real.exp 8) * norm_T p A φ) * (ENNReal.ofReal (Real.exp 8) * norm_T p A' φ)) :=
        mul_le_mul' d1 ((norm_T_mul_le p c1.1 c2.1 φ).trans (mul_le_mul' (b1 hA) (b1 hA')))
    _ = (ENNReal.ofReal (Real.exp 32) * ENNReal.ofReal (Real.exp 8) * ENNReal.ofReal (Real.exp 8)) * norm_T p A φ * norm_T p A' φ := by ring
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]; norm_num

/-- **The contraction bound.** -/
theorem stB_diff_T : ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {S : Matrix V V ℝ}, S.PosSemidef →
    ∀ {p : Seminorm ℝ (V → ℝ)} {θ : ℝ}, 0 < θ → θ ≤ 1 → Integrable (fun z => p z ^ 2) (mom_ga S) → ∫ z, p z ^ 2 ∂(mom_ga S) ≤ θ →
    ∀ {A A' : (V → ℝ) → ℂ}, mom_pol 5 A → mom_pol 5 A' → ∀ φ,
      norm_T p (stB_fam S A A' 1 - A * A') φ ≤ ENNReal.ofReal (C * θ) * norm_T p A φ * norm_T p A' φ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 27 := ⟨_, rfl⟩
  obtain ⟨C, hC, H⟩ := stB_interp n (by omega)
  obtain ⟨e₀, he₀, he⟩ : ∃ e₀ : ℝ, 0 < e₀ ∧ Real.exp 48 = e₀ := ⟨_, Real.exp_pos _, rfl⟩
  refine ⟨((n + 1 : ℕ) : ℝ) * C * e₀ + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro V _ _ S hS p θ h0 h1 hi hp A A' hA hA' φ
  obtain ⟨β, b1, b2⟩ := H θ h0 h1
  let u : Fin (n + 1) → ℝ := fun i => ((i : ℕ) : ℝ) / n / θ
  have u0 : ∀ i, 0 ≤ u i := fun i => by positivity
  have u1 : ∀ i, u i * θ ≤ 1 := fun i => by
    simp only [u]; rw [div_mul_cancel₀ _ h0.ne']
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.1 i.2) (by positivity)
  have e : stB_fam S A A' 1 - A * A' = ∑ i, (β i : ℂ) • stB_fam S A A' (u i) := by
    rw [stB_fam_diff hS hA.1 hA'.1]
    simp only [stB_cr, stB_fam_eq hS hA.1 hA'.1, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hk : i.1 + i.2.1 + i.2.2 ≤ n := by
      simp only [stB_I, mem_product, mem_range] at hi; omega
    simp only [smul_smul _ _ (stB_c i • stB_t S A A' i)]
    rw [← sum_smul, b2 _ hk]
  have sm : ∀ t, ContDiff ℝ ∞ (stB_fam S A A' t) := fun t =>
    stB_eDl_smooth hS ((stB_eDl_smooth hS hA.1 _ _).mul (stB_eDl_smooth hS hA'.1 _ _)) _ _
  rw [e]
  refine (stB_T_sum p φ univ fun i _ => stB_cs (sm (u i)) _).trans ?_
  calc _ ≤ ∑ i : Fin (n + 1), ENNReal.ofReal (C * θ) * (ENNReal.ofReal e₀ * norm_T p A φ * norm_T p A' φ) := by
        refine sum_le_sum fun i _ => ?_
        rw [stB_T_smul p (sm (u i))]
        rw [← he]
        refine mul_le_mul' ?_ (stB_fam_T hS h0 hi hp hA hA' (u0 i) (u1 i) φ)
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (b1 i)
    _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (C * θ) * e₀) * norm_T p A φ * norm_T p A' φ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (p := ((n + 1 : ℕ) : ℝ) * (C * θ)) (by positivity), ENNReal.ofReal_mul (p := ((n + 1 : ℕ) : ℝ)) (by positivity), ENNReal.ofReal_natCast]; ring
    _ ≤ _ := by
        refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
        nlinarith

/-- `e^{cΔ} - 1` is of the order of the second moment. -/
theorem stB_heat_sub_gen (K : ℕ) (hS : S.PosSemidef) {p : Seminorm ℝ (V → ℝ)} {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hi : Integrable (fun z => p z ^ 2) (mom_ga S))
    (hp : ∫ z, p z ^ 2 ∂(mom_ga S) ≤ θ) {k : ℕ} {F : (V → ℝ) → ℂ} (hF : mom_pol (k + 1) F) {c : ℝ} (hc : |c| ≤ 1) (φ) :
    norm_T p (mom_eDl c S (K + 1) F - F) φ ≤ ENNReal.ofReal (K * (1 + (k : ℝ) ^ 2) ^ K * θ) * norm_T p F φ := by
  have e : mom_eDl c S (K + 1) F - F = ∑ m ∈ range K, ((c ^ (m + 1) / (m + 1).factorial : ℝ) : ℂ) • (mom_Dl S)^[m + 1] F := by
    rw [stB_eDl_eq, sum_range_succ']
    simp only [stB_cr]; simp
  have sm : ∀ m, ContDiff ℝ ∞ ((mom_Dl S)^[m] F) := fun m => stB_Dl_iter_smooth hS hF.1 m
  rw [e]
  refine (stB_T_sum p φ _ fun m _ => stB_cs (sm (m + 1)) _).trans ?_
  calc _ ≤ ∑ m ∈ range K, ENNReal.ofReal ((1 + (k : ℝ) ^ 2) ^ K * θ) * norm_T p F φ := by
        refine sum_le_sum fun m hm => ?_
        rw [stB_T_smul p (sm (m + 1))]
        refine (mul_le_mul_right (mom_Dl_T_iter hS hF h0 hi hp φ (m + 1)) _).trans ?_
        rw [← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have a1 : |c| ^ (m + 1) / (m + 1).factorial ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact (pow_le_one₀ (abs_nonneg _) hc).trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
        have a2 : ((k : ℝ) ^ 2 * θ) ^ (m + 1) ≤ (1 + (k : ℝ) ^ 2) ^ K * θ := by
          have : θ ^ (m + 1) ≤ θ := by
            calc θ ^ (m + 1) ≤ θ ^ 1 := pow_le_pow_of_le_one h0.le h1 (by omega)
              _ = θ := pow_one _
          rw [mul_pow]
          refine mul_le_mul ?_ this (by positivity) (by positivity)
          calc ((k : ℝ) ^ 2) ^ (m + 1) ≤ (1 + (k : ℝ) ^ 2) ^ (m + 1) := by gcongr; linarith
            _ ≤ _ := pow_le_pow_right₀ (by nlinarith [sq_nonneg (k : ℝ)]) (by have := mem_range.1 hm; omega)
        calc _ ≤ 1 * ((1 + (k : ℝ) ^ 2) ^ K * θ) := mul_le_mul a1 a2 (by positivity) zero_le_one
          _ = _ := one_mul _
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast; congr 2; ring

/-- `F_S[A;A']` loses two powers of the field. -/
theorem stB_diff_pol (hS : S.PosSemidef) {A A' : (V → ℝ) → ℂ} (hA : mom_pol 5 A) (hA' : mom_pol 5 A') : mom_pol 7 (stB_fam S A A' 1 - A * A') := by
  have low : ∀ {K : ℕ} {F : (V → ℝ) → ℂ} (m : ℕ), mom_pol (K + 2) F → 1 ≤ m → mom_pol K ((mom_Dl S)^[m] F) := fun {K F} m hF hm => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, Function.iterate_succ_apply]
    exact mom_Dl_iter_pol hS (mom_Dl_deg hS hF) m
  rw [stB_fam_diff hS hA.1 hA'.1]
  refine stA_pol_sum _ fun i _ => ?_
  rcases Nat.eq_zero_or_pos (i.1 + i.2.1 + i.2.2) with h | h
  · rw [h]; simpa using stA_pol_z 7
  · refine mom_pol.smul (mom_pol.smul ?_ _) _
    have p1 := mom_Dl_iter_pol hS hA i.2.1
    have p2 := mom_Dl_iter_pol hS hA' i.2.2
    by_cases h1 : 1 ≤ i.1
    · exact low _ (stA_mul (a := 4) (b := 4) le_rfl p1 p2) h1
    · refine mom_Dl_iter_pol hS ?_ _
      by_cases h2 : 1 ≤ i.2.1
      · exact stA_mul (a := 2) (b := 4) le_rfl (low (K := 3) _ hA h2) p2
      · exact stA_mul (a := 4) (b := 2) le_rfl p1 (low (K := 3) _ hA' (by omega))
end lap

section dep
variable {M : ℕ} [NeZero M] {S : Matrix (norm_Site 4 M) (norm_Site 4 M) ℝ} {F G : (norm_Site 4 M → ℝ) → ℂ} {Y : Set (norm_Site 4 M)}
theorem stB_dep_mono {Y' : Set (norm_Site 4 M)} (hF : norm_Dep F Y) (h : Y ⊆ Y') : norm_Dep F Y' := fun φ ψ e => hF φ ψ fun x hx => e x (h hx)
theorem stB_dep_mul (hF : norm_Dep F Y) (hG : norm_Dep G Y) : norm_Dep (F * G) Y := fun φ ψ e => by
  simp only [Pi.mul_apply]; rw [hF φ ψ e, hG φ ψ e]
theorem stB_Dl_dep (ih : norm_Dep F Y) : norm_Dep (mom_Dl S F) Y := by
  intro φ ψ hφ
  simp only [mom_Dl]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 2
  have e1 : (fun z => F (z + (ψ - φ))) = F := funext fun z => norm_Dep_van ih z (ψ - φ) fun x hx => by simp [hφ x hx]
  have e2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) 2 (ψ - φ) φ
  rw [e1] at e2
  rw [e2, add_sub_cancel]
theorem stB_heat_dep (hF : norm_Dep F Y) (c : ℝ) (K : ℕ) : norm_Dep (mom_eDl c S K F) Y := fun φ ψ hφ => by
  have : ∀ m, norm_Dep ((mom_Dl S)^[m] F) Y := fun m => by
    induction m with
    | zero => exact hF
    | succ m ih => rw [Function.iterate_succ_apply']; exact stB_Dl_dep ih
  simp only [mom_eDl]
  exact Finset.sum_congr rfl fun m _ => by rw [this m φ ψ hφ]
end dep
end Rg
