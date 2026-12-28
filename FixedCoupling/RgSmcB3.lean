import FixedCoupling.RgSmcB2
import FixedCoupling.RgSmaC3
/-!
# Prop. S, part B3: from the coarse field to the spins: smearing by `𝔨`, `𝔇`; superpositions; averages of the coarse field on the scale `R_b` (`smc_V`)
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- `|f|` smeared by `|𝔨|`. -/
noncomputable def smc_sm (F : sm_Fam) (a : ℝ) (f : F.Site a → ℝ) (u : F.Site a) : ℝ := ∑ x, |f x| * |F.kk a x u|
lemma smc_sm_nn (f : F.Site a → ℝ) (u : F.Site a) : 0 ≤ smc_sm F a f u := sum_nonneg fun _ _ => by positivity

section
variable (K : smb_Kn F a k)
include K
lemma smc_near (u : F.Site a) (f : F.Site a → ℝ) {c : ℝ} (h : ∀ x, u ∈ smb_cu x (k * smb_s F a) → |f x| ≤ c) : smc_sm F a f u ≤ 81 * k ^ 5 * c := by
  classical
  have s0 : (0 : ℝ) < smb_s F a := by have := K.s1; exact_mod_cast this
  have c0 : 0 ≤ c := (abs_nonneg _).trans (h u (by rw [smb_cu_mem]; intro i; simp [smb_ab]))
  unfold smc_sm
  calc _ ≤ ∑ x ∈ smb_cu u (k * smb_s F a), c * (k / (smb_s F a : ℝ) ^ 4) := by
        rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ smb_cu u (k * smb_s F a))]
        have z : ∑ x ∈ univ.filter (fun x => ¬ x ∈ smb_cu u (k * smb_s F a)), |f x| * |F.kk a x u| = 0 := sum_eq_zero fun x hx => by
          have : F.kk a x u = 0 := by by_contra hk; exact (mem_filter.1 hx).2 (smb_cu_symm.1 (K.ks x u hk))
          rw [this, abs_zero, mul_zero]
        rw [z, add_zero, filter_mem_eq_inter, univ_inter]
        exact sum_le_sum fun x hx => mul_le_mul (h x (smb_cu_symm.1 hx)) (K.kb x u) (abs_nonneg _) c0
    _ = (smb_cu u (k * smb_s F a)).card * (c * (k / (smb_s F a : ℝ) ^ 4)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 81 * k ^ 4 * smb_s F a ^ 4 * (c * (k / (smb_s F a : ℝ) ^ 4)) := mul_le_mul_of_nonneg_right (smb_near u K.k1 K.s1) (by positivity)
    _ = _ := by field_simp

/-- **From `χ` to the spins.** -/
theorem smc_GGk (B : sm_Base F) (O : smb_Ok F a t) {f ψ : F.Site a → ℝ} {m : ℝ} (hψ : ∀ u, smc_sm F a f u ≤ ψ u) (hm : ∀ x, |f x| ≤ m) :
    F.GGk a t (fun x => a ^ 3 * f x) (fun x => a ^ 3 * f x) ≤ F.GG a t ψ ψ + 81 * k ^ 5 * (a * smb_s F a) ^ 2 * m * (a ^ 4 * ∑ x, |f x|) := by
  classical
  have a0 := O.a0
  have s0 : (0 : ℝ) < smb_s F a := by have := K.s1; exact_mod_cast this
  have G0 := fun x y => sm_G2_nn B (t := t) (show 0 ≤ F.ra a by linarith [O.r1]) x y
  have kf : ∀ u, |F.kf a (fun x => a ^ 3 * f x) u| ≤ a ^ 3 * ψ u := fun u => by
    unfold sm_Fam.kf
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hψ u) (by positivity)))
    unfold smc_sm; rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]; ring
  have p0 : ∀ u, 0 ≤ ψ u := fun u => (smc_sm_nn f u).trans (hψ u)
  unfold sm_Fam.GGk
  refine add_le_add ?_ ?_
  · unfold sm_Fam.GG
    calc _ ≤ a ^ 2 * ∑ u, ∑ v, a ^ 3 * ψ u * F.G2 a t u v * (a ^ 3 * ψ v) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (kf u) (G0 u v)) (kf v) (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (p0 u)) (G0 u v))
      _ = _ := by
          simp only [mul_sum]
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
          rw [abs_of_nonneg (p0 u), abs_of_nonneg (p0 v)]; ring
  · have row : ∀ x, ∑ y, |F.DD a x y| * |f y| ≤ 81 * k ^ 5 * smb_s F a ^ 2 * m := fun x => by
      have m0 : 0 ≤ m := (abs_nonneg _).trans (hm x)
      calc _ ≤ ∑ y ∈ smb_cu x (k * smb_s F a), k / (smb_s F a : ℝ) ^ 2 * m := by
            rw [← sum_filter_add_sum_filter_not univ (fun y => y ∈ smb_cu x (k * smb_s F a))]
            have z : ∑ y ∈ univ.filter (fun y => ¬ y ∈ smb_cu x (k * smb_s F a)), |F.DD a x y| * |f y| = 0 := sum_eq_zero fun y hy => by
              have : F.DD a x y = 0 := by by_contra hk; exact (mem_filter.1 hy).2 (K.ds x y hk)
              rw [this, abs_zero, zero_mul]
            rw [z, add_zero, filter_mem_eq_inter, univ_inter]
            exact sum_le_sum fun y _ => mul_le_mul (K.db x y) (hm y) (abs_nonneg _) (by positivity)
        _ = (smb_cu x (k * smb_s F a)).card * (k / (smb_s F a : ℝ) ^ 2 * m) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 81 * k ^ 4 * smb_s F a ^ 4 * (k / (smb_s F a : ℝ) ^ 2 * m) := mul_le_mul_of_nonneg_right (smb_near x K.k1 K.s1) (by positivity)
        _ = _ := by field_simp
    calc _ ≤ ∑ x, a ^ 3 * |f x| * (a ^ 3 * ∑ y, |F.DD a x y| * |f y|) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]; ring
      _ ≤ ∑ x, a ^ 3 * |f x| * (a ^ 3 * (81 * k ^ 5 * smb_s F a ^ 2 * m)) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (row x) (by positivity)) (by positivity)
      _ = _ := by rw [← sum_mul, ← mul_sum]; ring
end

/-- Superposition. -/
lemma smc_super (B : sm_Base F) (O : smb_Ok F a t) {ι : Type*} (s : Finset ι) {p b : ι → ℝ} {q : ι → F.Site a → ℝ} {f : F.Site a → ℝ} (p0 : ∀ i ∈ s, 0 ≤ p i) (q0 : ∀ i ∈ s, ∀ y, 0 ≤ q i y)
    (hf : ∀ y, |f y| ≤ ∑ i ∈ s, p i * q i y) (hq : ∀ i ∈ s, F.GG a t (q i) (q i) ≤ b i ^ 2) (b0 : ∀ i ∈ s, 0 ≤ b i) : F.GG a t f f ≤ (∑ i ∈ s, p i * b i) ^ 2 := by
  have g0 : ∀ y, 0 ≤ ∑ i ∈ s, p i * q i y := fun y => sum_nonneg fun i hi => mul_nonneg (p0 i hi) (q0 i hi y)
  have h1 := sma_cGG_mono (F := F) (a := a) (t := t) B O (f := f) (f₁ := fun y => ∑ i ∈ s, p i * q i y) (f' := f) (f₁' := fun y => ∑ i ∈ s, p i * q i y) (fun y => (hf y).trans (le_abs_self _)) (fun y => (hf y).trans (le_abs_self _))
  refine h1.trans ?_
  have e : F.GG a t (fun y => ∑ i ∈ s, p i * q i y) (fun y => ∑ i ∈ s, p i * q i y) = ∑ i ∈ s, ∑ j ∈ s, p i * p j * F.GG a t (q i) (q j) := by
    unfold sm_Fam.GG
    have e1 : ∀ x y, |∑ i ∈ s, p i * q i x| * F.G2 a t x y * |∑ i ∈ s, p i * q i y| = ∑ i ∈ s, ∑ j ∈ s, p i * p j * (|q i x| * F.G2 a t x y * |q j y|) := fun x y => by
      rw [abs_of_nonneg (g0 x), abs_of_nonneg (g0 y), sum_mul, sum_mul_sum]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [abs_of_nonneg (q0 i hi x), abs_of_nonneg (q0 j hj y)]; ring
    simp only [e1]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e, sq, sum_mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have h2 := sma_cGG_cs (F := F) (a := a) (t := t) B O (q i) (q j)
  have h3 : √(F.GG a t (q i) (q i)) ≤ b i := Real.sqrt_le_iff.2 ⟨b0 i hi, hq i hi⟩
  have h4 : √(F.GG a t (q j) (q j)) ≤ b j := Real.sqrt_le_iff.2 ⟨b0 j hj, hq j hj⟩
  calc _ ≤ p i * p j * (b i * b j) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (b0 i hi))) (mul_nonneg (p0 i hi) (p0 j hj))
    _ = _ := by ring
lemma smc_GG_smul (f : F.Site a → ℝ) (c : ℝ) : F.GG a t (fun y => c * f y) (fun y => c * f y) = c ^ 2 * F.GG a t f f := by
  unfold sm_Fam.GG
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [abs_mul, abs_mul, ← sq_abs c]; ring

/-- A ball of radius `c₁R` is a superposition of balls of radius `R`. -/
lemma smc_cover (B : sm_Base F) (O : smb_Ok F a t) {R c₁ b : ℝ} (aR : a ≤ R) (RP : R ≤ a * (F.L ^ F.N a : ℕ)) (c1 : 1 ≤ c₁) (b0 : 0 ≤ b) (x : F.Site a) {f : F.Site a → ℝ} {m : ℝ} (m0 : 0 ≤ m)
    (hf : ∀ y, |f y| ≤ m ∧ (f y ≠ 0 → F.dst a x y ≤ c₁ * R)) (hq : ∀ z, F.dst a x z ≤ (c₁ + 1) * R → F.GG a t (fun y => if F.dst a z y ≤ R then 1 else 0) (fun y => if F.dst a z y ≤ R then 1 else 0) ≤ b ^ 2) :
    F.GG a t f f ≤ (20736 * (c₁ + 1) ^ 4 * m * b) ^ 2 := by
  classical
  have a0 := O.a0
  have R0 : 0 < R := lt_of_lt_of_le a0 aR
  set s := univ.filter fun z => F.dst a x z ≤ (c₁ + 1) * R with hs
  set nR := R ^ 4 / (256 * a ^ 4) with hn
  have n0 : 0 < nR := by positivity
  have low : ∀ y : F.Site a, nR ≤ (univ.filter fun z => F.dst a z y ≤ R).card := fun y => by
    have := smc_cnt_low a0 aR RP y
    have e : (univ.filter fun z => F.dst a z y ≤ R) = univ.filter fun z => smc_d a y z ≤ R := by ext z; simp only [mem_filter, mem_univ, true_and]; rw [smc_d_symm]; rfl
    rw [e, hn, div_le_iff₀ (by positivity)]
    linarith
  have up : (s.card : ℝ) ≤ 81 * ((c₁ + 1) * R) ^ 4 / a ^ 4 := by
    have := smc_cnt a0 (show a ≤ (c₁ + 1) * R by nlinarith) x
    rw [le_div_iff₀ (by positivity)]; rw [mul_comm]; exact this
  have k := smc_super B O s (p := fun _ => m / nR) (b := fun _ => b) (q := fun z y => if F.dst a z y ≤ R then 1 else 0) (f := f) (fun _ _ => by positivity) (fun _ _ y => by split_ifs <;> norm_num) (fun y => ?_)
    (fun z hz => hq z (mem_filter.1 hz).2) (fun _ _ => b0)
  · refine k.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ?_ 2)
    rw [sum_const, nsmul_eq_mul]
    calc _ ≤ 81 * ((c₁ + 1) * R) ^ 4 / a ^ 4 * (m / nR * b) := mul_le_mul_of_nonneg_right up (by positivity)
      _ = _ := by rw [hn]; field_simp; ring
  · by_cases h0 : f y = 0
    · rw [h0, abs_zero]; exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    have hy := (hf y).2 h0
    have sub : (univ.filter fun z => F.dst a z y ≤ R) ⊆ s := fun z hz => by
      rw [hs, mem_filter]; refine ⟨mem_univ _, ?_⟩
      have h1 := smc_d_tri a0.le x y z
      have h2 := (mem_filter.1 hz).2
      have h3 : smc_d a y z = F.dst a z y := smc_d_symm y z
      change smc_d a x z ≤ _
      have h4 : smc_d a x y = F.dst a x y := rfl
      rw [h3, h4] at h1; linarith
    calc _ ≤ m := (hf y).1
      _ = m / nR * nR := by field_simp
      _ ≤ m / nR * (univ.filter fun z => F.dst a z y ≤ R).card := mul_le_mul_of_nonneg_left (low y) (by positivity)
      _ = ∑ z ∈ univ.filter (fun z => F.dst a z y ≤ R), m / nR * (if F.dst a z y ≤ R then 1 else 0) := by
          rw [sum_congr rfl fun z hz => by rw [ite_eq_left (mem_filter.1 hz).2, mul_one], sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
end Rg
