import FixedCoupling.RgSmcC55
import FixedCoupling.RgSmcC57
/-!
# The other modes, part C59: the equation of motion for products of linear forms
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ} {ι : Type*} [Fintype ι]

lemma smc_Po.prodF {ι : Type*} (s : Finset ι) {f : ι → F.Fld a → ℝ} (h : ∀ j ∈ s, smc_Po (f j)) : smc_Po fun χ => ∏ j ∈ s, f j χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smc_Po.const (V := F.Site a) 1
  | insert j s hj ih =>
    simp only [prod_insert hj]
    exact (h j (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
lemma smc_PoL (g : F.Site a → ℝ) : smc_Po (F.lin a g) := by have := smc_Po.lin fun z : F.Site a => a ^ 3 * g z; simpa only [← smc_linE] using this

/-- The size of a family of linear forms. -/
noncomputable def smc_BB (F : sm_Fam) (a t : ℝ) (i : ℕ) (f : ι → F.Site a → ℝ) : ℝ := 1 + ∑ j, smc_E F a t i fun z => a ^ 3 * f j z

lemma smc_BB_eq (f : ι → F.Site a → ℝ) (i : ℕ) : smc_BB F a t i f = 1 + ∑ j, (1 + ∫ χ, F.lin a (f j) χ ^ (2 * (i + 1)) ∂F.law a t) := by
  unfold smc_BB smc_E; simp only [← smc_linE]
lemma smc_BB1 (f : ι → F.Site a → ℝ) (i : ℕ) : 1 ≤ smc_BB F a t i f := by
  have : 0 ≤ ∑ j, smc_E F a t i fun z => a ^ 3 * f j z := sum_nonneg fun j _ => by linarith [smc_E1 (F := F) (a := a) (t := t) i fun z => a ^ 3 * f j z]
  unfold smc_BB; linarith

lemma smc_lin_sum (s : Finset ι) (f : ι → F.Site a → ℝ) (χ : F.Fld a) : F.lin a (fun x => ∑ j ∈ s, f j x) χ = ∑ j ∈ s, F.lin a (f j) χ := by
  unfold sm_Fam.lin; simp only [sum_mul]; rw [sum_comm, mul_sum]

lemma smc_ps (s : Finset ι) (x : ι → ℝ) (m : ℕ) : (∑ j ∈ s, x j) ^ (2 * (m + 1)) ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (2 * m + 1) * ∑ j, x j ^ (2 * (m + 1)) := by
  have ev : ∀ y : ℝ, y ^ (2 * (m + 1)) = |y| ^ (2 * m + 1 + 1) := fun y => by rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]; exact (Even.pow_abs ⟨m + 1, two_mul _⟩ _).symm
  simp only [ev]
  have n0 : 0 ≤ ∑ j, |x j| ^ (2 * m + 1 + 1) := sum_nonneg fun _ _ => by positivity
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [sum_empty, abs_zero]; rw [zero_pow (by omega)]; positivity
  have c0 : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have h := pow_sum_div_card_le_sum_pow (s := s) (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (2 * m + 1)
  rw [div_le_iff₀ (by positivity)] at h
  have cc : (#s : ℝ) ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) := by exact_mod_cast (card_le_univ s).trans (Nat.le_succ _)
  calc _ ≤ (∑ j ∈ s, |x j|) ^ (2 * m + 1 + 1) := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _
    _ ≤ (∑ j ∈ s, |x j| ^ (2 * m + 1 + 1)) * (#s : ℝ) ^ (2 * m + 1) := h
    _ ≤ (∑ j, |x j| ^ (2 * m + 1 + 1)) * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (2 * m + 1) := mul_le_mul (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => by positivity) (pow_le_pow_left₀ c0.le cc _) (by positivity) n0
    _ = _ := mul_comm _ _

lemma smc_Esum (A : smb_At F a t k) (i : ℕ) (f : ι → F.Site a → ℝ) (s : Finset ι) : smc_E F a t i (fun z => a ^ 3 * ∑ j ∈ s, f j z) ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (2 * i + 1) * smc_BB F a t i f := by
  have := A.pr
  have D1 : 1 ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (2 * i + 1) := one_le_pow₀ (by push_cast; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)])
  set D := ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (2 * i + 1)
  have I : ∀ j, Integrable (fun χ => F.lin a (f j) χ ^ (2 * (i + 1))) (F.law a t) := fun j => ((smc_PoL (f j)).pow _).int A
  have h : ∫ χ, (∑ j ∈ s, F.lin a (f j) χ) ^ (2 * (i + 1)) ∂F.law a t ≤ D * ∑ j, ∫ χ, F.lin a (f j) χ ^ (2 * (i + 1)) ∂F.law a t := by
    rw [← integral_finsetSum _ fun j _ => I j, ← integral_const_mul]
    exact integral_mono (((smc_Po.sum s fun j _ => smc_PoL (f j)).pow _).int A) ((integrable_finsetSum _ fun j _ => I j).const_mul D) fun χ => smc_ps s (fun j => F.lin a (f j) χ) i
  have e : smc_E F a t i (fun z => a ^ 3 * ∑ j ∈ s, f j z) = 1 + ∫ χ, (∑ j ∈ s, F.lin a (f j) χ) ^ (2 * (i + 1)) ∂F.law a t := by
    unfold smc_E
    have : ∀ χ : F.Fld a, ∑ z, a ^ 3 * (∑ j ∈ s, f j z) * χ z = ∑ j ∈ s, F.lin a (f j) χ := fun χ => by rw [← smc_lin_sum]; exact (smc_linE (fun x => ∑ j ∈ s, f j x) χ).symm
    simp only [this]
  rw [e, smc_BB_eq, sum_add_distrib]
  have : 0 ≤ ∑ j : ι, (1 : ℝ) := sum_nonneg fun _ _ => zero_le_one
  nlinarith [mul_nonneg (by linarith : 0 ≤ D) this]

lemma smc_pb (T : Finset ι) (x : ι → ℝ) {m : ℕ} (hT : #T ≤ 2 * m) (m0 : 1 ≤ m): |∏ j ∈ T, x j| ≤ 1 + ∑ j, x j ^ (2 * m) := by
  have n0 : ∀ j, 0 ≤ x j ^ (2 * m) := fun j => Even.pow_nonneg ⟨m, two_mul m⟩ _
  have s0 : 0 ≤ ∑ j, x j ^ (2 * m) := sum_nonneg fun j _ => n0 j
  rcases T.eq_empty_or_nonempty with rfl | hs
  · simp; exact s0
  obtain ⟨j0, _, h⟩ := exists_max_image T (fun j => |x j|) hs
  rw [abs_prod]
  calc _ ≤ |x j0| ^ #T := by
        rw [← prod_const]; exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) h
    _ ≤ 1 + |x j0| ^ (2 * m) := by
        rcases le_total |x j0| 1 with q | q
        · have := pow_le_one₀ (n := #T) (abs_nonneg (x j0)) q; have := pow_nonneg (abs_nonneg (x j0)) (2 * m); linarith
        · have := pow_le_pow_right₀ q hT; linarith
    _ = 1 + x j0 ^ (2 * m) := by rw [Even.pow_abs ⟨m, two_mul m⟩]
    _ ≤ _ := by linarith [single_le_sum (f := fun j => x j ^ (2 * m)) (fun j _ => n0 j) (mem_univ j0)]

lemma smc_prodB (A : smb_At F a t k) (i : ℕ) (f : ι → F.Site a → ℝ) (T : Finset ι) (hT : #T ≤ 2 * (i + 1)) : |∫ χ, ∏ j ∈ T, F.lin a (f j) χ ∂F.law a t| ≤ smc_BB F a t i f := by
  have := A.pr
  have I : ∀ j, Integrable (fun χ => F.lin a (f j) χ ^ (2 * (i + 1))) (F.law a t) := fun j => ((smc_PoL (f j)).pow _).int A
  have I2 := integrable_finsetSum univ fun j _ => I j
  refine abs_integral_le_integral_abs.trans ((integral_mono ((smc_Po.prodF T fun j _ => smc_PoL (f j)).abs.int A) ((integrable_const (1 : ℝ)).add I2) fun χ => smc_pb T (fun j => F.lin a (f j) χ) hT (by omega)).trans ?_)
  have e : ∫ χ, (1 + ∑ j, F.lin a (f j) χ ^ (2 * (i + 1))) ∂F.law a t = 1 + ∑ j, ∫ χ, F.lin a (f j) χ ^ (2 * (i + 1)) ∂F.law a t := by
    skip
    rw [integral_add (integrable_const _) I2, integral_finsetSum _ fun j _ => I j]; simp
  refine (le_of_eq e).trans ?_
  rw [smc_BB_eq, sum_add_distrib]
  have : 0 ≤ ∑ j : ι, (1 : ℝ) := sum_nonneg fun _ _ => zero_le_one
  linarith

/-- Polarisation under the integral. -/
lemma smc_polI [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ι → Ω → ℝ) (W : Ω → ℝ) (hI : ∀ A : Finset ι, Integrable (fun o => (∑ j ∈ A, X j o) ^ Fintype.card ι * W o) P) :
    ∑ A ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ #A * ∫ o, (∑ j ∈ A, X j o) ^ Fintype.card ι * W o ∂P = (-1) ^ Fintype.card ι * (Fintype.card ι).factorial * ∫ o, (∏ j, X j o) * W o ∂P := by
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun A _ => (hI A).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun o => ?_)
  dsimp only
  rw [← mul_assoc, ← smc_pol, sum_mul]; exact sum_congr rfl fun A _ => by ring

lemma smc_polA {k N : ℕ} {ι : Type*} [Fintype ι] (Q : Finset ι → ℝ) (q M : ℝ) (e : ∑ A ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ #A * Q A = (-1) ^ k * (N.factorial : ℝ) * q) (h : ∀ A, |Q A| ≤ M) : |q| ≤ 2 ^ Fintype.card ι * M := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (h ∅)
  have h1 : |∑ A ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ #A * Q A| ≤ 2 ^ Fintype.card ι * M := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun A _ => ?_).trans (le_of_eq (by rw [sum_const, card_powerset, card_univ, nsmul_eq_mul]; push_cast; rfl)))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h A
  rw [e, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast] at h1
  have : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
  nlinarith [abs_nonneg q]

theorem smc_masP [DecidableEq ι] (B : sm_Base F) (D : sm_Dict F) (HLP : sm_LPex F) {K : ℝ} (K0 : 0 < K) (H : smc_HK F K) {G h0 : R5 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {κ : ℝ} (e : ∀ p : S4, h0 p = -sphLap G p + (2 - κ) * G p) (hh : Continuous h0)
    {Cf : ℝ} (Cf0 : 0 ≤ Cf) (i : ℕ) (hn : Fintype.card ι ≤ 2 * i + 1) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t →
    ∀ f : ι → F.Site a → ℝ, (∀ j y, |f j y| ≤ Cf * F.O3 a y) →
      |∫ χ, (∏ j, F.lin a (f j) χ) * F.lin a (smc_w3 F h0 a) χ ∂F.law a t - ∑ j, (F.I a fun y => f j y * (F.Om a y * G (stereo (bx_torY a y)))) * ∫ χ, ∏ l ∈ univ.erase j, F.lin a (f l) χ ∂F.law a t
        - (2 * F.tau a t - κ) * ∫ χ, (∏ j, F.lin a (f j) χ) * F.lin a (smc_w3 F G a) χ ∂F.law a t| ≤ ε * smc_BB F a t i f := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  set n := Fintype.card ι with hnd
  set De := ((n + 1 : ℕ) : ℝ) ^ (2 * i + 1) with hDe
  have De0 : 0 < De := by positivity
  filter_upwards [hA, smc_mas B D HLP K0 H hG e hh (Cf := n * Cf) (by positivity) i n hn (show 0 < ε / (2 ^ n * De) by positivity)] with a hA hm t ht f hf
  have A := hA t ht.1
  have := A.pr
  have o := fun y : F.Site a => (smb_O3_pos y).le
  have h := fun s : Finset ι => hm t ht (fun y => ∑ j ∈ s, f j y) fun y => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hf j y).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_assoc]
    have : (#s : ℝ) ≤ n := by exact_mod_cast card_le_univ s
    exact mul_le_mul_of_nonneg_right this (mul_nonneg Cf0 (o y))
  simp only [smc_lin_sum] at h
  have pX := fun j => smc_PoL (F := F) (f j)
  have pS := fun s : Finset ι => smc_Po.sum s fun j _ => pX j
  have e1 := smc_polI (P := F.law a t) (fun j => F.lin a (f j)) (F.lin a (smc_w3 F h0 a)) fun s => (((pS s).pow _).mul (smc_PoL _)).int A
  have e3 := smc_polI (P := F.law a t) (fun j => F.lin a (f j)) (F.lin a (smc_w3 F G a)) fun s => (((pS s).pow _).mul (smc_PoL _)).int A
  set c := fun j => F.I a fun y => f j y * (F.Om a y * G (stereo (bx_torY a y))) with hc
  have ec : ∀ s : Finset ι, (F.I a fun y => (∑ j ∈ s, f j y) * (F.Om a y * G (stereo (bx_torY a y)))) = ∑ j ∈ s, c j := fun s => by
    rw [hc]; unfold sm_Fam.I; simp only [sum_mul]; rw [sum_comm, mul_sum]
  simp only [ec] at h
  have e2 : ∑ s ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ #s * (n * (∑ j ∈ s, c j) * ∫ χ, (∑ j ∈ s, F.lin a (f j) χ) ^ (n - 1) ∂F.law a t) = (-1) ^ n * n.factorial * ∑ j, c j * ∫ χ, ∏ l ∈ univ.erase j, F.lin a (f l) χ ∂F.law a t := by
    have i2 : ∀ s : Finset ι, Integrable (fun χ => (∑ j ∈ s, F.lin a (f j) χ) ^ (n - 1)) (F.law a t) := fun s => ((pS s).pow _).int A
    have i3 : ∀ j, Integrable (fun χ => ∏ l ∈ univ.erase j, F.lin a (f l) χ) (F.law a t) := fun j => (smc_Po.prodF _ fun l _ => pX l).int A
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun s _ => ((i2 s).const_mul _).const_mul _, ← integral_finsetSum _ fun j _ => (i3 j).const_mul _, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun χ => ?_)
    dsimp only
    rw [← smc_pol']; exact sum_congr rfl fun s _ => by ring
  have key := smc_polA (k := n) (N := n) (M := ε / 2 ^ n * smc_BB F a t i f) _ (∫ χ, (∏ j, F.lin a (f j) χ) * F.lin a (smc_w3 F h0 a) χ ∂F.law a t - ∑ j, c j * ∫ χ, ∏ l ∈ univ.erase j, F.lin a (f l) χ ∂F.law a t
        - (2 * F.tau a t - κ) * ∫ χ, (∏ j, F.lin a (f j) χ) * F.lin a (smc_w3 F G a) χ ∂F.law a t) (by
    rw [mul_sub, mul_sub, ← e1, ← e2, ← mul_assoc _ (2 * F.tau a t - κ), mul_comm _ (2 * F.tau a t - κ), mul_assoc (2 * F.tau a t - κ), ← e3, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by rw [mul_left_comm (2 * F.tau a t - κ), ← mul_sub, ← mul_sub]) fun s => (h s).trans (by
      calc _ ≤ ε / (2 ^ n * De) * (De * smc_BB F a t i f) := mul_le_mul_of_nonneg_left (smc_Esum A i f s) (by positivity)
        _ = _ := by field_simp)
  refine key.trans (le_of_eq ?_)
  rw [← hnd]; field_simp
end Rg
