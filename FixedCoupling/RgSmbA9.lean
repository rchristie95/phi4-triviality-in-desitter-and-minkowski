import FixedCoupling.RgSmbA7
import FixedCoupling.RgSmbA8
/-!
# P4, part 9: the quadratic form of the coarse field against `Q`

`smb_form`: `⟨(∑ h χ)²⟩ ≤ C (∑p)² (a² Q(r) + r⁶)` for `|h| ≤ ∑ p_x 1_{cube(x,r)}`, `r ≥ s = L^{J+m}`; for the absolute kernel `GGk`.
-/
open MeasureTheory Filter Topology FlatTriviality Finset
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
variable {F : sm_Fam} {a t : ℝ}

lemma smb_cu_len {n : ℕ} [NeZero n] {x y : Tor n} {r : ℕ} (h : cov_len (y - x) ≤ r) : y ∈ smb_cu x r := by
  rw [smb_cu_mem]
  intro i
  rw [← smb_ab_neg, neg_sub]
  refine le_trans ?_ h
  unfold cov_len
  exact single_le_sum (f := fun i => ((y - x) i).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma smb_len_cu {n : ℕ} [NeZero n] {x y : Tor n} {r : ℕ} (h : y ∈ smb_cu x r) : cov_len (y - x) ≤ 4 * r := by
  unfold cov_len
  calc _ ≤ ∑ i : Fin 4, r := sum_le_sum fun i _ => by
        have := (smb_cu_mem.1 h) i
        rw [← smb_ab_neg, neg_sub] at this; exact this
    _ = _ := by simp

lemma smb_cu_cardx {n : ℕ} [NeZero n] (x : Tor n) (r : ℕ) : ((smb_cu x r).card : ℝ) ≤ (2 * r + 1) ^ 4 := by
  classical
  have h : (smb_cu x r).card ≤ (smb_cu (0 : Tor n) r).card := by
    refine card_le_card_of_injOn (fun u => x - u) (fun u hu => ?_) fun u _ v _ h => sub_right_injective h
    rw [mem_coe, smb_cu_mem] at hu ⊢
    intro i; rw [Pi.zero_apply, zero_sub, smb_ab_neg]; exact hu i
  exact le_trans (by exact_mod_cast h) (smb_cu_card r)

lemma smb_cu_mono {n : ℕ} [NeZero n] {x y : Tor n} {r r' : ℕ} (hr : r ≤ r') (h : y ∈ smb_cu x r) : y ∈ smb_cu x r' := by
  rw [smb_cu_mem] at *; exact fun i => (h i).trans hr

/-- `s = L^{J+m}`, the block side of the coarse field. -/
noncomputable def smb_s (F : sm_Fam) (a : ℝ) : ℕ := F.L ^ (F.J a + F.m a)

/-- The kernels of the coarse field at one spacing, constant `k`. -/
structure smb_Kn (F : sm_Fam) (a : ℝ) (k : ℕ) : Prop where
  k1 : 1 ≤ k
  s1 : 1 ≤ smb_s F a
  kb : ∀ x y, |F.kk a x y| ≤ k / (smb_s F a : ℝ) ^ 4
  ks : ∀ x y, F.kk a x y ≠ 0 → y ∈ smb_cu x (k * smb_s F a)
  db : ∀ x y, |F.DD a x y| ≤ k / (smb_s F a : ℝ) ^ 2
  ds : ∀ x y, F.DD a x y ≠ 0 → y ∈ smb_cu x (k * smb_s F a)

lemma smb_near {n : ℕ} [NeZero n] (x : Tor n) {k s : ℕ} (k1 : 1 ≤ k) (s1 : 1 ≤ s) : ((smb_cu x (k * s)).card : ℝ) ≤ 81 * k ^ 4 * s ^ 4 := by
  refine (smb_cu_cardx x _).trans ?_
  have : (1 : ℝ) ≤ k * s := by exact_mod_cast Nat.mul_pos k1 s1
  push_cast
  calc _ ≤ (3 * (k * s : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    _ = _ := by ring

/-- A kernel of size `c`, range `R`, applied to a superposition of cubes. -/
lemma smb_ker {n : ℕ} [NeZero n] {K : Tor n → Tor n → ℝ} {c A : ℝ} {R r : ℕ} (c0 : 0 ≤ c) (hK : ∀ x u, |K x u| ≤ c) (sK : ∀ x u, K x u ≠ 0 → u ∈ smb_cu x R)
    (hA : ∀ u : Tor n, ((smb_cu u R).card : ℝ) * c ≤ A) {h p : Tor n → ℝ} (p0 : ∀ x, 0 ≤ p x) (hh : ∀ y, |h y| ≤ ∑ x, p x * if y ∈ smb_cu x r then 1 else 0) (u : Tor n) :
    |∑ x, h x * K x u| ≤ ∑ z, A * p z * if u ∈ smb_cu z (r + R) then 1 else 0 := by
  classical
  have hK' : ∀ x, |K x u| ≤ if x ∈ smb_cu u R then c else 0 := fun x => by
    by_cases h : K x u = 0
    · rw [h, abs_zero]; split_ifs; exacts [c0, le_rfl]
    · rw [ite_eq_left (smb_cu_symm.1 (sK x u h))]; exact hK x u
  calc _ ≤ ∑ x, |h x| * |K x u| := (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => abs_mul _ _)
    _ ≤ ∑ x, (∑ z, p z * if x ∈ smb_cu z r then 1 else 0) * if x ∈ smb_cu u R then c else 0 :=
        sum_le_sum fun x _ => mul_le_mul (hh x) (hK' x) (abs_nonneg _) ((abs_nonneg _).trans (hh x))
    _ = ∑ z, p z * ∑ x, (if x ∈ smb_cu z r then 1 else 0) * if x ∈ smb_cu u R then c else 0 := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => mul_assoc _ _ _
    _ ≤ _ := by
        refine sum_le_sum fun z _ => ?_
        rw [mul_comm A, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (p0 z)
        by_cases hu : u ∈ smb_cu z (r + R)
        · rw [ite_eq_left hu, mul_one]
          calc _ ≤ ∑ x, if x ∈ smb_cu u R then c else 0 := sum_le_sum fun x _ => by split_ifs <;> simp [c0]
            _ = (smb_cu u R).card * c := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
            _ ≤ A := hA u
        · rw [ite_eq_right hu, mul_zero]
          refine le_of_eq (sum_eq_zero fun x _ => ?_)
          by_cases h1 : x ∈ smb_cu z r
          · rw [ite_eq_right fun h2 => hu (smb_cu_tri h1 (smb_cu_symm.1 h2)), mul_zero]
          · rw [ite_eq_right h1, zero_mul]

/-- The constant of `smb_form`. -/
noncomputable def smb_c1 (k : ℕ) : ℝ := 256 * 256 * (2 * (k + 2)) ^ 8 * (81 * k ^ 5) ^ 2 + 81 * (81 * k ^ 5)
lemma smb_c1_pos {k : ℕ} (k1 : 1 ≤ k) : 0 < smb_c1 k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast k1
  unfold smb_c1; positivity

theorem smb_form (B : sm_Base F) (O : smb_Ok F a t) {k : ℕ} (K : smb_Kn F a k) {h p : F.Site a → ℝ} (p0 : ∀ x, 0 ≤ p x) {r : ℕ} (sr : smb_s F a ≤ r) (hr : 2 * r < F.L ^ F.N a)
    (hh : ∀ y, |h y| ≤ ∑ x, p x * if y ∈ smb_cu x r then 1 else 0) :
    F.GGk a t h h ≤ smb_c1 k * (∑ x, p x) ^ 2 * (a ^ 2 * smb_Q F a t r + (r : ℝ) ^ 6) := by
  classical
  have a0 := O.a0
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast K.k1
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast K.s1
  have sr' : (smb_s F a : ℝ) ≤ r := by exact_mod_cast sr
  have r1 : (1 : ℝ) ≤ r := s1.trans sr'
  have P0 : 0 ≤ ∑ x, p x := sum_nonneg fun x _ => p0 x
  have Q0 := smb_Q_nn B (t := t) (by linarith [O.r1]) r
  have A1 : ∀ u : F.Site a, ((smb_cu u (k * smb_s F a)).card : ℝ) * (k / (smb_s F a : ℝ) ^ 4) ≤ 81 * k ^ 5 := fun u => by
    calc _ ≤ 81 * k ^ 4 * (smb_s F a : ℝ) ^ 4 * (k / (smb_s F a : ℝ) ^ 4) := mul_le_mul_of_nonneg_right (smb_near u K.k1 K.s1) (by positivity)
      _ = _ := by field_simp
  have A2 : ∀ u : F.Site a, ((smb_cu u (k * smb_s F a)).card : ℝ) * (k / (smb_s F a : ℝ) ^ 2) ≤ 81 * k ^ 5 * (r : ℝ) ^ 2 := fun u => by
    calc _ ≤ 81 * k ^ 4 * (smb_s F a : ℝ) ^ 4 * (k / (smb_s F a : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (smb_near u K.k1 K.s1) (by positivity)
      _ = 81 * k ^ 5 * (smb_s F a : ℝ) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  -- the spins
  have h1 : a ^ 2 * (∑ u, ∑ v, |F.kf a h u| * F.G2 a t u v * |F.kf a h v|) ≤ 256 * 256 * (2 * (k + 2)) ^ 8 * (81 * k ^ 5) ^ 2 * (∑ x, p x) ^ 2 * (a ^ 2 * smb_Q F a t r) := by
    have h2 := smb_cov B O (f := F.kf a h) (p := fun z => 81 * k ^ 5 * p z) (fun z => mul_nonneg (by positivity) (p0 z)) (r := r + k * smb_s F a)
      fun u => smb_ker (by positivity) K.kb K.ks A1 p0 hh u
    have h3 := smb_Qscale B O (R := r + k * smb_s F a) hr
    have h4 : (2 * (((r + k * smb_s F a : ℕ) : ℝ) + r) + 1) / (r + 1) ≤ 2 * (k + 2) := by
      rw [div_le_iff₀ (by positivity)]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left sr' (by positivity : (0 : ℝ) ≤ k)]
    unfold sm_Fam.GG at h2
    rw [← mul_sum] at h2
    have a8 : 0 < a ^ 8 := by positivity
    have h5 : (∑ u, ∑ v, |F.kf a h u| * F.G2 a t u v * |F.kf a h v|) ≤ 256 * (81 * k ^ 5 * ∑ x, p x) ^ 2 * (256 * (2 * (k + 2)) ^ 8 * smb_Q F a t r) := by
      refine le_of_mul_le_mul_left (h2.trans ?_) a8
      calc _ = a ^ 8 * (256 * (81 * k ^ 5 * ∑ x, p x) ^ 2 * smb_Q F a t (r + k * smb_s F a)) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)) a8.le
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 8) (by norm_num)) Q0
    calc _ ≤ a ^ 2 * _ := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  -- the noise
  have h2 : |∑ x, ∑ y, h x * F.DD a x y * h y| ≤ 81 * (81 * k ^ 5) * (∑ x, p x) ^ 2 * (r : ℝ) ^ 6 := by
    have b1 : ∀ y, |∑ x, h x * F.DD a x y| ≤ 81 * k ^ 5 * (r : ℝ) ^ 2 * ∑ x, p x := fun y => by
      refine (smb_ker (by positivity) K.db K.ds A2 p0 hh y).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun z _ => mul_le_of_le_one_right (mul_nonneg (by positivity) (p0 z)) (by split_ifs <;> norm_num)
    have b2 : ∑ y, |h y| ≤ 81 * (r : ℝ) ^ 4 * ∑ x, p x := by
      refine (sum_le_sum fun y _ => hh y).trans ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one, mul_comm]
      refine mul_le_mul_of_nonneg_right ((smb_cu_cardx z r).trans ?_) (p0 z)
      calc _ ≤ (3 * (r : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = _ := by ring
    calc _ = |∑ y, (∑ x, h x * F.DD a x y) * h y| := by rw [sum_comm]; simp only [sum_mul]
      _ ≤ ∑ y, 81 * k ^ 5 * (r : ℝ) ^ 2 * (∑ x, p x) * |h y| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (b1 y) (abs_nonneg _))
      _ ≤ 81 * k ^ 5 * (r : ℝ) ^ 2 * (∑ x, p x) * (81 * (r : ℝ) ^ 4 * ∑ x, p x) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left b2 (by positivity)
      _ = _ := by ring
  unfold sm_Fam.GGk smb_c1
  refine (add_le_add h1 h2).trans ?_
  have q0 : 0 ≤ a ^ 2 * smb_Q F a t r := by positivity
  have r6 : 0 ≤ (r : ℝ) ^ 6 := by positivity
  have c1 : 0 ≤ 256 * 256 * (2 * ((k : ℝ) + 2)) ^ 8 * (81 * k ^ 5) ^ 2 * (∑ x, p x) ^ 2 := by positivity
  have c2 : 0 ≤ 81 * (81 * (k : ℝ) ^ 5) * (∑ x, p x) ^ 2 := by positivity
  nlinarith [mul_nonneg c1 r6, mul_nonneg c2 q0]
end Rg
