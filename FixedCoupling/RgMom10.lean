import FixedCoupling.RgMom9

/-!
`notes/t3_covariance.md`, Section 4, first tool for Lemmas 7 and 7a: on the torus `(ℤ/n)⁴`, for **all** `t ≥ 1/2`, also
larger than the torus,
`|D^w φ*_t(x, y)| ≤ C t^(-4-k)`, `k = |w| ≥ 1` (`mom_ker_torus`, `φ*_t` the kernel of `P_t(λ)`).

The text uses this "on `ℤ⁴` or the torus" and proves it for `ℤ⁴`. For `t` below half the side it carries over, since
nothing overlaps. For larger `t` the wrapped kernel of `ℤ⁴` gives only `n⁻⁴ t^(-k)`, which is not enough; for `k = 0`
the bound is false (the zero mode contributes `n⁻⁴` at mass zero). Here is a proof for `k ≥ 1` with the finite
Fourier sum: the differences remove the zero mode, and the other modes have `|p| ≥ 2π/n`.
Needed: `k + 10 ≤ 2N`; the text has `N₀ ≥ 2p + 13`, `k ≤ 2p + 8`.
-/

open Finset MeasureTheory Complex Polynomial
open scoped Real

namespace Rg

variable {n : ℕ} [NeZero n]

/-! ### Two sums over the torus -/

lemma mom_vma_sum (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ k : ZMod n, g k.valMinAbs.natAbs ≤ 2 * ∑ j ∈ range (n + 1), g j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (n + 1))
    (g := fun k : ZMod n => k.valMinAbs.natAbs) (fun k _ => by
      have := ZMod.natAbs_valMinAbs_le k
      exact Finset.mem_range.2 (by omega)), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : (univ.filter fun k : ZMod n => k.valMinAbs.natAbs = j) ⊆ {((j:ℤ) : ZMod n), ((-(j:ℤ) : ℤ) : ZMod n)} := by
    intro k hk
    have h2 := (Finset.mem_filter.1 hk).2
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Int.natAbs_eq k.valMinAbs with h | h
    · left; rw [← h2, ← h, ZMod.coe_valMinAbs]
    · right; rw [← h2, ← h, ZMod.coe_valMinAbs]
  have h3 : ((univ.filter fun k : ZMod n => k.valMinAbs.natAbs = j).card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_le_card h1).trans Finset.card_le_two
  calc _ = ∑ k ∈ univ.filter (fun k : ZMod n => k.valMinAbs.natAbs = j), g j :=
        Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
    _ = (univ.filter fun k : ZMod n => k.valMinAbs.natAbs = j).card * g j := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (hg j)

/-- `∑_(j ≤ m) (1 + κj)^(-3/2) ≤ 1 + 2/κ`. -/
lemma mom_sum_half {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    ∑ j ∈ range (m + 1), (√(1 + κ * j) ^ 3)⁻¹ ≤ 1 + 2 / κ * (1 - (√(1 + κ * m))⁻¹) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    set u := √(1 + κ * m) with hu
    set w := √(1 + κ * ((m + 1 : ℕ) : ℝ)) with hw
    have hu0 : 0 < u := Real.sqrt_pos.2 (by positivity)
    have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
    have hu2 : u ^ 2 = 1 + κ * m := Real.sq_sqrt (by positivity)
    have hw2 : w ^ 2 = 1 + κ * ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have huw : u ≤ w := Real.sqrt_le_sqrt (by push_cast; nlinarith)
    have h1 : κ = (w - u) * (w + u) := by push_cast at hw2; linear_combination hu2 - hw2
    have h2 : 2 / κ * (u⁻¹ - w⁻¹) = 2 / (u * w * (w + u)) := by
      have : w - u ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact hκ.ne' h1
      rw [h1]; field_simp
    have h3 : (w ^ 3)⁻¹ ≤ 2 / (u * w * (w + u)) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : u * w * (w + u) ≤ w * w * (w + w) := by gcongr
      nlinarith
    have h4 : 1 + 2 / κ * (1 - w⁻¹) = 1 + 2 / κ * (1 - u⁻¹) + 2 / κ * (u⁻¹ - w⁻¹) := by ring
    rw [h4, h2]
    linarith

/-- `∑_z (1 + κ|z|)^(-6) ≤ (2 + 4/κ)⁴` on the torus, for any length `ρ` that is at least the sup distance. -/
lemma mom_sum_torus {κ : ℝ} (hκ : 0 < κ) (ρ : norm_Site 4 n → ℝ)
    (hρ : ∀ z i, (((z i).valMinAbs.natAbs : ℕ) : ℝ) ≤ ρ z) :
    ∑ z, ((1 + κ * ρ z) ^ 6)⁻¹ ≤ (2 + 4 / κ) ^ 4 := by
  classical
  set g : ℕ → ℝ := fun j => (√(1 + κ * j) ^ 3)⁻¹ with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have h1 : ∑ k : ZMod n, g k.valMinAbs.natAbs ≤ 2 + 4 / κ := by
    refine (mom_vma_sum g hg0).trans ?_
    have h2 := mom_sum_half hκ n
    have h3 : 2 / κ * (1 - (√(1 + κ * n))⁻¹) ≤ 2 / κ * 1 := by
      gcongr
      have : 0 ≤ (√(1 + κ * n))⁻¹ := by positivity
      linarith
    calc _ ≤ 2 * (1 + 2 / κ * 1) := by gcongr; linarith
      _ = _ := by ring
  have h2 : ∀ z : norm_Site 4 n, ((1 + κ * ρ z) ^ 6)⁻¹ ≤ ∏ i, g (z i).valMinAbs.natAbs := fun z => by
    have h0 : 0 ≤ ρ z := (Nat.cast_nonneg _).trans (hρ z 0)
    have h3 : ∀ i, (√(1 + κ * ρ z) ^ 3)⁻¹ ≤ g (z i).valMinAbs.natAbs := fun i => by
      have := hρ z i
      have h5 : 0 < √(1 + κ * (((z i).valMinAbs.natAbs : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
      simp only [hg]
      gcongr
    calc ((1 + κ * ρ z) ^ 6)⁻¹ = ∏ _i : Fin 4, (√(1 + κ * ρ z) ^ 3)⁻¹ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul,
            show 3 * 4 = 2 * 6 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => h3 i
  refine (Finset.sum_le_sum fun z _ => h2 z).trans ?_
  have h3 := Finset.prod_univ_sum (fun _ : Fin 4 => (univ : Finset (ZMod n)))
    (fun _ k => g k.valMinAbs.natAbs)
  rw [Fintype.piFinset_univ] at h3
  rw [← h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hg0 _) h1 4

/-! ### The finite Fourier transform -/

/-- The momentum of a mode, in `(-π, π]⁴`. -/
noncomputable def mom_th (k : norm_Site 4 n) (i : Fin 4) : ℝ := 2 * π * (k i).valMinAbs / n

lemma mom_th_char (k : ZMod n) (x : ℤ) :
    cexp (((2 * π * k.valMinAbs / n * x : ℝ) : ℂ) * I) = ZMod.stdAddChar (k * (x : ZMod n)) := by
  have h1 : k * (x : ZMod n) = ((k.valMinAbs * x : ℤ) : ZMod n) := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs]
  rw [h1, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

lemma mom_orth (x : Fin 4 → ℤ) : ∑ k : norm_Site 4 n, cexp ((cov_dot (mom_th k) x : ℂ) * I) =
    if mom_pr n x = 0 then ((n:ℂ) ^ 4) else 0 := by
  classical
  have h1 : ∀ k : norm_Site 4 n, cexp ((cov_dot (mom_th k) x : ℂ) * I) =
      ∏ i, (ZMod.stdAddChar (k i * (x i : ZMod n)) : ℂ) := fun k => by
    simp only [← mom_th_char]
    rw [← Complex.exp_sum, cov_dot]; congr 1; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [mom_th]; push_cast; ring
  simp only [h1]
  have h3 := Finset.prod_univ_sum (fun _ : Fin 4 => (univ : Finset (ZMod n)))
    (fun i k => (ZMod.stdAddChar (k * (x i : ZMod n)) : ℂ))
  rw [Fintype.piFinset_univ] at h3
  rw [← h3]
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  split_ifs with hx
  · have : ∀ i, (x i : ZMod n) = 0 := fun i => congrFun hx i
    simp [this]
  · obtain ⟨i, hi⟩ : ∃ i, (x i : ZMod n) ≠ 0 := by
      by_contra hc; push Not at hc; exact hx (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The inversion formula for a wrapped kernel. -/
lemma mom_inv (f : cov_Alg (Fin 4 → ℤ)) (x : Fin 4 → ℤ) :
    ((((AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ (mom_pr n) f).coeff (mom_pr n x) : ℝ)) : ℂ) =
      ((n:ℂ) ^ 4)⁻¹ * ∑ k : norm_Site 4 n, cov_chi (mom_th k) f * cexp (-(cov_dot (mom_th k) x : ℂ) * I) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, _root_.add_apply, ofReal_add, hf, hg, ← mul_add,
      ← Finset.sum_add_distrib]
    simp only [map_add, add_mul]
  | single a r =>
    have h1 : AddMonoidAlgebra.single a r = r • cov_s a := by simp [cov_s]
    have h2 : ∀ p, cov_chi p (r • cov_s a) * cexp (-(cov_dot p x : ℂ) * I) =
        (r:ℂ) * cexp ((cov_dot p (a - x) : ℂ) * I) := by
      intro p
      rw [map_smul, cov_chi_s, Complex.real_smul, mul_assoc, ← Complex.exp_add]
      have := cov_dot_add p (a - x) x
      rw [sub_add_cancel] at this
      rw [this]; congr 2; push_cast; ring
    have h3 : AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ (mom_pr n) (cov_s a) = cov_s (mom_pr n a) := by
      simp [cov_s, AddMonoidAlgebra.mapDomainAlgHom]
    rw [h1]
    simp only [h2]
    rw [← Finset.mul_sum, mom_orth, map_smul, h3, AddMonoidAlgebra.coeff_smul, _root_.smul_apply, cov_s,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hn : ((n:ℂ) ^ 4) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne n)
    by_cases hax : mom_pr n a = mom_pr n x
    · simp only [hax, map_sub, sub_self, ite_true, smul_eq_mul, mul_one]
      rw [mul_comm (r:ℂ), inv_mul_cancel_left₀ hn]
    · simp [hax, sub_eq_zero]
      exact fun h => absurd h.symm hax

omit [NeZero n] in
lemma mom_unit_pr : (cov_unit n) = fun i => mom_pr n (cov_unitZ i) := by
  ext i j
  by_cases h : j = i
  · subst h; simp [cov_unit, mom_pr_apply, cov_unitZ]
  · simp [cov_unit, mom_pr_apply, cov_unitZ, h]

lemma mom_kerT_diffs (k m2 : ℝ) (q : ℝ[X]) (as : List (Fin 4 → ℤ)) (x : Fin 4 → ℤ) :
    ((cov_diffs (as.map (mom_pr n)) (cov_ker (cov_unit n) k m2 q) (mom_pr n x) : ℝ) : ℂ) =
      ((n:ℂ) ^ 4)⁻¹ * ∑ p : norm_Site 4 n, ((q.eval (cov_sym k m2 (mom_th p)) : ℝ) : ℂ) *
        cov_dsym (mom_th p) as * cexp (-(cov_dot (mom_th p) x : ℂ) * I) := by
  induction as generalizing x with
  | nil =>
    simp only [List.map_nil, cov_diffs, cov_dsym, List.prod_nil, mul_one]
    rw [cov_ker, mom_unit_pr, ← cov_al_map, Polynomial.aeval_algHom_apply, mom_inv]
    simp only [cov_chi_poly]
  | cons a as ih =>
    rw [List.map_cons, cov_diffs, cov_diff, ofReal_sub, ← map_add, ih, ih, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [cov_dsym, List.map_cons, List.prod_cons]
    rw [cov_dot_add, show -((cov_dot (mom_th p) x + cov_dot (mom_th p) a : ℝ) : ℂ) * I =
      -(cov_dot (mom_th p) x : ℂ) * I + -(cov_dot (mom_th p) a : ℂ) * I by push_cast; ring, Complex.exp_add]
    ring

/-- The difference of the kernel on the torus is at most the sum of the symbol against `|p|^k`. -/
lemma mom_kerT_le (k m2 : ℝ) (q : ℝ[X]) (as : List (Fin 4 → ℤ)) (h : ∀ a ∈ as, cov_IsStep a)
    (z : norm_Site 4 n) :
    |cov_diffs (as.map (mom_pr n)) (cov_ker (cov_unit n) k m2 q) z| ≤ ((n:ℝ) ^ 4)⁻¹ *
      ∑ p : norm_Site 4 n, |q.eval (cov_sym k m2 (mom_th p))| * ‖mom_th p‖ ^ as.length := by
  obtain ⟨x, rfl⟩ : ∃ x, mom_pr n x = z := ⟨fun i => (z i).valMinAbs, by
    ext i; rw [mom_pr_apply, ZMod.coe_valMinAbs]⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, mom_kerT_diffs, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine norm_sum_le_of_le _ fun p _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖cexp (-(cov_dot (mom_th p) x : ℂ) * I)‖ = 1 := by
    rw [← ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [h2, mul_one]
  exact mul_le_mul_of_nonneg_left (cov_dsym_le h _) (abs_nonneg _)

/-! ### The bound for all `t` -/

variable {N : ℕ} {h f : ℝ → ℝ}

lemma mom_th_norm (p : norm_Site 4 n) (i : Fin 4) :
    (((p i).valMinAbs.natAbs : ℕ) : ℝ) ≤ n / 5 * ‖mom_th p‖ := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 := norm_le_pi_norm (mom_th p) i
  rw [mom_th, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hn,
    div_le_iff₀ hn] at h1
  have h2 : (((p i).valMinAbs.natAbs : ℕ) : ℝ) = |((p i).valMinAbs : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [h2]
  have h3 : 5 * |((p i).valMinAbs : ℝ)| ≤ 2 * π * |((p i).valMinAbs : ℝ)| :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (abs_nonneg _)
  linarith

lemma mom_th_box (p : norm_Site 4 n) : mom_th p ∈ cov_box4 := by
  intro i _
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 := ZMod.valMinAbs_mem_Ioc (p i)
  have h2 : -(n:ℝ) < (p i).valMinAbs * 2 := by exact_mod_cast h1.1
  have h3 : ((p i).valMinAbs : ℝ) * 2 ≤ n := by exact_mod_cast h1.2
  have hpi := Real.pi_pos
  constructor
  · rw [mom_th, lt_div_iff₀ hn]; nlinarith
  · rw [mom_th, div_le_iff₀ hn]; nlinarith

/-- The pointwise bound of the summand. -/
lemma mom_summand (H : cov_Cut N h f) {k : ℕ} (hk : k + 10 ≤ 2 * N) : ∃ C, 0 ≤ C ∧
    ∀ aD a t : ℝ, |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ t → ∀ p ∈ cov_box4,
      |(cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) p)| * ‖p‖ ^ k ≤
        C * (t ^ k)⁻¹ * ((1 + t / 5 * ‖p‖) ^ 10)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := cov_P_decay H (by omega)
  refine ⟨5 ^ k * C, by positivity, fun aD a t hD ha ha1 ht p hp => ?_⟩
  obtain ⟨h1, -⟩ := cov_sym_ge hD ha hp
  obtain ⟨h3, h4⟩ := cov_sym_mem hD ha ha1 p
  set x := cov_sym (1/7) (a / (1 + aD)) p with hx
  have ht0 : 0 < t := by linarith
  have hP := cov_P_nonneg H (by omega) ht0 h3 h4
  have h5 := hC t x ht h3 h4
  have hs := Real.sqrt_nonneg x
  set Pv := (cov_P h t).eval x
  set u := 1 + t * √x with hu
  have hu1 : 1 ≤ u := by rw [hu]; nlinarith [mul_nonneg ht0.le hs]
  set b := 1 + t / 5 * ‖p‖ with hb
  have hb0 : 0 < b := by positivity
  have hbu : b ≤ u := by rw [hb, hu]; nlinarith
  have hpk : t ^ k * ‖p‖ ^ k ≤ 5 ^ k * b ^ k := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [hb]; linarith
  rw [abs_of_nonneg hP, mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc Pv * ‖p‖ ^ k * (t ^ k * b ^ 10) = Pv * (t ^ k * ‖p‖ ^ k) * b ^ 10 := by ring
    _ ≤ Pv * (5 ^ k * b ^ k) * b ^ 10 := by gcongr
    _ = 5 ^ k * (Pv * b ^ (k + 10)) := by ring
    _ ≤ 5 ^ k * (Pv * u ^ (k + 10)) := by gcongr
    _ ≤ 5 ^ k * (Pv * u ^ (2 * N)) := by gcongr
    _ ≤ 5 ^ k * C := by gcongr

/-- **`|D^w φ*_t(x,y)| ≤ C t^(-4-k)`, `k = |w| ≥ 1`, on the torus, for all `t ≥ 1/2`.** `C` does not depend on the
size of the torus. -/
theorem mom_ker_torus (H : cov_Cut N h f) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 10 ≤ 2 * N) : ∃ C, 0 ≤ C ∧
    ∀ (n : ℕ) [NeZero n] (aD a t : ℝ), |aD| ≤ 1/2 → 0 ≤ a → a ≤ 1 → 1/2 ≤ t → ∀ as : List (Fin 4 → ℤ),
      (∀ b ∈ as, cov_IsStep b) → as.length = k → ∀ z,
      |cov_diffs (as.map (mom_pr n)) (cov_ker (cov_unit n) (1/7) (a / (1 + aD)) (cov_P h t)) z| ≤
        C * (t ^ (k + 4))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := mom_summand H hk
  refine ⟨C * 6 ^ 4, by positivity, fun n _ aD a t hD ha ha1 ht as has hlen z => ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht0 : 0 < t := by linarith
  refine (mom_kerT_le _ _ _ as has z).trans ?_
  rw [hlen]
  set κ := t / n with hκ
  have hκ0 : 0 < κ := by positivity
  set ρ : norm_Site 4 n → ℝ := fun p => n / 5 * ‖mom_th p‖ with hρ
  have hρ0 : ∀ p, 0 ≤ ρ p := fun p => by positivity
  have hb : ∀ p, t / 5 * ‖mom_th p‖ = κ * ρ p := fun p => by simp only [hκ, hρ]; field_simp
  have key : ∀ m : ℝ, 0 < m → (m ≤ κ ∧ (m = 1 ∨ m = κ)) → ∀ p : norm_Site 4 n,
      |(cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) (mom_th p))| * ‖mom_th p‖ ^ k ≤
        C * (t ^ k)⁻¹ * ((max 1 κ) ^ 4)⁻¹ * ((1 + m * ρ p) ^ 6)⁻¹ := by
    intro m hm0 hm p
    by_cases hp : p = 0
    · have : mom_th p = 0 := by ext i; simp [mom_th, hp]
      rw [this, norm_zero, zero_pow (by omega), mul_zero]; positivity
    refine (hC aD a t hD ha ha1 ht _ (mom_th_box p)).trans ?_
    rw [hb]
    have h1 : 1 ≤ ρ p := by
      obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
        by_contra hc; push Not at hc; exact hp (funext hc)
      refine le_trans ?_ (mom_th_norm p i)
      have : 1 ≤ (p i).valMinAbs.natAbs := by
        rw [Nat.one_le_iff_ne_zero, Int.natAbs_ne_zero]
        exact fun h => hi ((ZMod.valMinAbs_eq_zero _).1 h)
      exact_mod_cast this
    have h2 : max 1 κ ≤ 1 + κ * ρ p := by
      refine max_le (by nlinarith [hρ0 p]) (by nlinarith)
    have h3 : 1 + m * ρ p ≤ 1 + κ * ρ p := by nlinarith [hρ0 p, hm.1]
    have h4 : 0 < 1 + m * ρ p := by nlinarith [hρ0 p]
    rw [mul_assoc (C * (t ^ k)⁻¹), ← mul_inv]
    have h5 : (max 1 κ) ^ 4 * (1 + m * ρ p) ^ 6 ≤ (1 + κ * ρ p) ^ 10 := by
      rw [show 10 = 4 + 6 by rfl, pow_add]
      gcongr
    gcongr
  have fin : ∀ m : ℝ, 0 < m → (m ≤ κ ∧ (m = 1 ∨ m = κ)) → ((max 1 κ) ^ 4)⁻¹ * (2 + 4 / m) ^ 4 ≤ (6 / κ) ^ 4 →
      ((n:ℝ) ^ 4)⁻¹ * ∑ p : norm_Site 4 n, |(cov_P h t).eval (cov_sym (1/7) (a / (1 + aD)) (mom_th p))| *
        ‖mom_th p‖ ^ k ≤ C * 6 ^ 4 * (t ^ (k + 4))⁻¹ := by
    intro m hm0 hm hs
    calc _ ≤ ((n:ℝ) ^ 4)⁻¹ * ∑ p : norm_Site 4 n,
          C * (t ^ k)⁻¹ * ((max 1 κ) ^ 4)⁻¹ * ((1 + m * ρ p) ^ 6)⁻¹ := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => key m hm0 hm p) (by positivity)
      _ = ((n:ℝ) ^ 4)⁻¹ * (C * (t ^ k)⁻¹ * ((max 1 κ) ^ 4)⁻¹ * ∑ p : norm_Site 4 n, ((1 + m * ρ p) ^ 6)⁻¹) := by
          rw [← Finset.mul_sum]
      _ ≤ ((n:ℝ) ^ 4)⁻¹ * (C * (t ^ k)⁻¹ * ((max 1 κ) ^ 4)⁻¹ * (2 + 4 / m) ^ 4) := by
          gcongr; exact mom_sum_torus hm0 ρ mom_th_norm
      _ = ((n:ℝ) ^ 4)⁻¹ * (C * (t ^ k)⁻¹ * (((max 1 κ) ^ 4)⁻¹ * (2 + 4 / m) ^ 4)) := by ring
      _ ≤ ((n:ℝ) ^ 4)⁻¹ * (C * (t ^ k)⁻¹ * (6 / κ) ^ 4) := by gcongr
      _ = _ := by rw [hκ, pow_add]; field_simp
  rcases le_total κ 1 with h1 | h1
  · refine fin κ hκ0 ⟨le_rfl, Or.inr rfl⟩ ?_
    rw [max_eq_left h1, one_pow, inv_one, one_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    rw [le_div_iff₀ hκ0, add_mul, div_mul_cancel₀ _ hκ0.ne']; linarith
  · refine fin 1 one_pos ⟨h1, Or.inl rfl⟩ (le_of_eq ?_)
    have e : (2 + 4 / (1:ℝ)) = 6 := by norm_num
    rw [max_eq_right h1, e, div_pow 6 κ, inv_mul_eq_div]

end Rg
