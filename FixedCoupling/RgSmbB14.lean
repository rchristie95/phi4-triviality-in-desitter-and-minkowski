import FixedCoupling.RgSmbB9
/-!
# P5, part 14: the kernels against the weight `Ω³` of `X`

`smb_hX_GG` : `⟨X²⟩`-kernel `≤ C(1+S)`; `smb_κ_sum` : `a³ ∑ w(z) K(δ_z, X) ≤ C (∬ w⁺ G Ω³ + 1)`.
-/
open MeasureTheory Filter Topology Finset FlatTriviality
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The lattice weight of `X`. -/
noncomputable def smb_hX (F : sm_Fam) (a : ℝ) (x : F.Site a) : ℝ := a ^ 3 * F.O3 a x
lemma smb_hX_lin (χ : F.Fld a) : F.lin a (F.O3 a) χ = ∑ x, smb_hX F a x * χ x := by
  unfold sm_Fam.lin smb_hX; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
lemma smb_O3_pos (x : F.Site a) : 0 < F.O3 a x := pow_pos (smb_Om_pos x) 3
lemma smb_Om2 (x : F.Site a) : F.Om a x ≤ 2 := by rw [smb_Om_eq, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (F.nr a x)]

/-- Sums of a kernel of size `c`, range `R`. -/
lemma smb_ksum {n : ℕ} [NeZero n] {K : Tor n → Tor n → ℝ} {c A : ℝ} {R : ℕ} (hK : ∀ x y, |K x y| ≤ c) (sK : ∀ x y, K x y ≠ 0 → y ∈ smb_cu x R) (hA : ∀ x : Tor n, ((smb_cu x R).card : ℝ) * c ≤ A) :
    (∀ x, ∑ y, |K x y| ≤ A) ∧ ∀ y, ∑ x, |K x y| ≤ A := by
  have key : ∀ (f : Tor n → ℝ) (x : Tor n), (∀ y, |f y| ≤ c) → (∀ y, f y ≠ 0 → y ∈ smb_cu x R) → ∑ y, |f y| ≤ A := fun f x h1 h2 => by
    rw [← sum_subset (subset_univ (smb_cu x R)) fun y _ hy => by rw [abs_eq_zero]; by_contra h; exact hy (h2 y h)]
    refine (sum_le_card_nsmul _ _ c fun y _ => h1 y).trans ?_
    rw [nsmul_eq_mul]; exact hA x
  exact ⟨fun x => key _ x (hK x) (sK x), fun y => key _ y (fun x => hK x y) fun x h => smb_cu_symm.1 (sK x y h)⟩

lemma smb_kk_sum (K : smb_Kn F a k) : (∀ x, ∑ y, |F.kk a x y| ≤ 81 * k ^ 5) ∧ ∀ y, ∑ x, |F.kk a x y| ≤ 81 * k ^ 5 := by
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast K.s1
  exact smb_ksum K.kb K.ks fun x => (mul_le_mul_of_nonneg_right (smb_near x K.k1 K.s1) (by positivity)).trans (le_of_eq (by field_simp))
lemma smb_DD_sum (K : smb_Kn F a k) : (∀ x, ∑ y, |F.DD a x y| ≤ 81 * k ^ 5 * (smb_s F a : ℝ) ^ 2) ∧ ∀ y, ∑ x, |F.DD a x y| ≤ 81 * k ^ 5 * (smb_s F a : ℝ) ^ 2 := by
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast K.s1
  exact smb_ksum K.db K.ds fun x => (mul_le_mul_of_nonneg_right (smb_near x K.k1 K.s1) (by positivity)).trans (le_of_eq (by field_simp))

/-- The constant. -/
noncomputable def smb_c10 (k : ℕ) : ℝ := 2049 ^ 3 * (81 * k ^ 5)
lemma smb_c10_1 {k : ℕ} (k1 : 1 ≤ k) : 1 ≤ smb_c10 k := by
  have : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast k1)
  unfold smb_c10; nlinarith
lemma smb_kf_hX (A : smb_At F a t k) (hr : a * (k * smb_s F a) ≤ 8) (v : F.Site a) : |F.kf a (smb_hX F a) v| ≤ smb_c10 k * (a ^ 3 * F.O3 a v) := by
  have a0 := A.O.a0
  unfold sm_Fam.kf
  have h : ∀ x, |smb_hX F a x * F.kk a x v| ≤ a ^ 3 * (2049 ^ 3 * F.O3 a v) * |F.kk a x v| := fun x => by
    by_cases h0 : F.kk a x v = 0
    · rw [h0]; simp
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold smb_hX
    rw [abs_of_pos (mul_pos (by positivity) (smb_O3_pos x))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := smb_Om_slow a0 (by push_cast; exact hr) (A.K.ks x v h0)
    unfold sm_Fam.O3; rw [← mul_pow]
    exact pow_le_pow_left₀ (smb_Om_pos x).le this 3
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h x).trans ?_)
  rw [← mul_sum]
  have := smb_O3_pos (F := F) (a := a) v
  calc _ ≤ a ^ 3 * (2049 ^ 3 * F.O3 a v) * (81 * k ^ 5) := mul_le_mul_of_nonneg_left ((smb_kk_sum A.K).2 v) (by positivity)
    _ = _ := by unfold smb_c10; ring

/-- The noise part against `Ω³`. -/
lemma smb_DD_hX (A : smb_At F a t k) (hs : a * smb_s F a ≤ 1) {w : F.Site a → ℝ} {b : ℝ} (b0 : 0 ≤ b) (w0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ b) : a ^ 3 * ∑ x, w x * ∑ y, |F.DD a x y| * smb_hX F a y ≤ b * (40000 * (81 * k ^ 5)) := by
  have a0 := A.O.a0
  have hp : ∀ y, 0 ≤ smb_hX F a y := fun y => mul_nonneg (by positivity) (smb_O3_pos y).le
  calc _ ≤ a ^ 3 * ∑ x, b * ∑ y, |F.DD a x y| * smb_hX F a y := by
        gcongr with x _
        · exact sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (hp y)
        · exact hw x
    _ = a ^ 3 * b * ∑ y, smb_hX F a y * ∑ x, |F.DD a x y| := by
        rw [← mul_sum, sum_comm]; simp only [mul_sum]
        exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    _ ≤ a ^ 3 * b * ∑ y, smb_hX F a y * (81 * k ^ 5 * (smb_s F a : ℝ) ^ 2) := by
        gcongr with y _
        · exact hp y
        · exact (smb_DD_sum A.K).2 y
    _ = b * (81 * k ^ 5) * (a * smb_s F a) ^ 2 * (a ^ 4 * ∑ y, F.O3 a y) := by
        rw [← sum_mul]; unfold smb_hX; rw [← mul_sum]; ring
    _ ≤ b * (81 * k ^ 5) * 1 * (a ^ 4 * (40000 / a ^ 4)) := by
        gcongr
        · exact mul_nonneg (by positivity) (sum_nonneg fun y _ => (smb_O3_pos y).le)
        · exact pow_le_one₀ (by positivity) hs
        · exact smb_O3_sum a0 A.a1
    _ = _ := by field_simp

/-- **`β²`.** -/
theorem smb_hX_GG (B : sm_Base F) (A : smb_At F a t k) (hr : a * (k * smb_s F a) ≤ 8) (hs : a * smb_s F a ≤ 1) : F.GGk a t (smb_hX F a) (smb_hX F a) ≤ (4 * smb_c10 k ^ 2 + 8 * (40000 * (81 * k ^ 5))) * (1 + F.S a t) := by
  have a0 := A.O.a0
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have G0 := sm_G2_nn B (t := t) r0
  have S0 := smb_S_nn B A
  have c0 : 0 ≤ smb_c10 k := by unfold smb_c10; positivity
  have h1 : a ^ 2 * ∑ u, ∑ v, |F.kf a (smb_hX F a) u| * F.G2 a t u v * |F.kf a (smb_hX F a) v| ≤ smb_c10 k ^ 2 * (4 * F.S a t) := by
    calc _ ≤ a ^ 2 * ∑ u, ∑ v, smb_c10 k * (a ^ 3 * F.O3 a u) * F.G2 a t u v * (smb_c10 k * (a ^ 3 * F.O3 a v)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (by positivity)
          have := smb_O3_pos (F := F) (a := a) u
          exact mul_le_mul (mul_le_mul_of_nonneg_right (smb_kf_hX A hr u) (G0 u v)) (smb_kf_hX A hr v) (abs_nonneg _) (mul_nonneg (by positivity) (G0 u v))
      _ = smb_c10 k ^ 2 * F.GG a t (F.O3 a) (F.O3 a) := by
          unfold sm_Fam.GG; simp only [mul_sum]
          exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [abs_of_pos (smb_O3_pos u), abs_of_pos (smb_O3_pos v)]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e := smb_S_GG B A.O
          have g0 : 0 ≤ F.GG a t (F.O3 a) (F.O3 a) := by unfold sm_Fam.GG; exact mul_nonneg (by positivity) (sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (mul_nonneg (abs_nonneg _) (G0 u v)) (abs_nonneg _))
          nlinarith [A.O.r1]
  have h2 : |∑ x, ∑ y, smb_hX F a x * F.DD a x y * smb_hX F a y| ≤ 8 * (40000 * (81 * k ^ 5)) := by
    have := smb_DD_hX A hs (w := fun x => F.O3 a x) (b := 8) (by norm_num) (fun x => (smb_O3_pos x).le) fun x => by
      have := pow_le_pow_left₀ (smb_Om_pos x).le (smb_Om2 x) 3
      unfold sm_Fam.O3; linarith
    refine le_trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _)) (le_trans (le_of_eq ?_) this)
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [abs_mul, abs_mul]; unfold smb_hX
    rw [abs_of_pos (mul_pos (by positivity) (smb_O3_pos x)), abs_of_pos (mul_pos (by positivity) (smb_O3_pos y))]; ring
  unfold sm_Fam.GGk
  have p : (0 : ℝ) ≤ 8 * (40000 * (81 * k ^ 5)) := by positivity
  nlinarith [mul_nonneg p S0, sq_nonneg (smb_c10 k)]

/-- **The kernel between a letter and `X`, summed.** -/
theorem smb_κ_sum (B : sm_Base F) (A : smb_At F a t k) (hr : 4 * (a * (k * smb_s F a)) ≤ 1) (hs : a * smb_s F a ≤ 1) {w : F.Site a → ℝ} {R : ℝ} (w0 : ∀ x, 0 ≤ w x) (w1 : ∀ x, w x ≤ F.Om a x) (w2 : ∀ x, w x ≠ 0 → F.nr a x ≤ R) :
    a ^ 3 * ∑ z, w z * F.GGk a t (smb_dl z) (smb_hX F a) ≤ 2049 * smb_c10 k ^ 2 * F.GG a t (fun u => if F.nr a u ≤ R + 1 then F.Om a u else 0) (F.O3 a) + 2 * (40000 * (81 * k ^ 5)) := by
  have a0 := A.O.a0
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have G0 := sm_G2_nn B (t := t) r0
  have c1 := smb_c10_1 A.K.k1
  have kd : ∀ z u, F.kf a (smb_dl z) u = F.kk a z u := fun z u => by unfold sm_Fam.kf smb_dl; simp [Pi.single_apply]
  set W : F.Site a → ℝ := fun u => if F.nr a u ≤ R + 1 then F.Om a u else 0 with hW
  have W0 : ∀ u, 0 ≤ W u := fun u => by simp only [hW]; split_ifs; exacts [(smb_Om_pos u).le, le_rfl]
  have col : ∀ u, ∑ z, w z * |F.kk a z u| ≤ 2049 * smb_c10 k * W u := fun u => by
    have h : ∀ z, w z * |F.kk a z u| ≤ 2049 * W u * |F.kk a z u| := fun z => by
      by_cases h0 : F.kk a z u = 0
      · rw [h0]; simp
      by_cases h1 : w z = 0
      · rw [h1, zero_mul]; have := W0 u; positivity
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have m := A.K.ks z u h0
      have n1 := smb_nr_cu a0 m
      push_cast at n1
      have : W u = F.Om a u := if_pos (by linarith [w2 z h1])
      rw [this]
      exact (w1 z).trans (smb_Om_slow a0 (by push_cast; linarith) m)
    refine (sum_le_sum fun z _ => h z).trans ?_
    rw [← mul_sum]
    have := W0 u
    calc _ ≤ 2049 * W u * (81 * k ^ 5) := mul_le_mul_of_nonneg_left ((smb_kk_sum A.K).2 u) (by positivity)
      _ ≤ 2049 * W u * smb_c10 k := by refine mul_le_mul_of_nonneg_left ?_ (by positivity); unfold smb_c10; exact le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by ring
  have e : ∀ z, F.GGk a t (smb_dl z) (smb_hX F a) ≤ a ^ 2 * (∑ u, ∑ v, |F.kk a z u| * F.G2 a t u v * (smb_c10 k * (a ^ 3 * F.O3 a v))) + ∑ y, |F.DD a z y| * smb_hX F a y := fun z => by
    unfold sm_Fam.GGk
    refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (by positivity)) ?_
    · rw [kd]; exact mul_le_mul_of_nonneg_left (smb_kf_hX A (by linarith) v) (mul_nonneg (abs_nonneg _) (G0 u v))
    · have : ∑ x, ∑ y, smb_dl z x * F.DD a x y * smb_hX F a y = ∑ y, F.DD a z y * smb_hX F a y := by
        rw [sum_eq_single z (fun x _ hx => by simp [smb_dl, Pi.single_apply, hx]) (by simp)]; simp [smb_dl]
      rw [this]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun y _ => ?_))
      rw [abs_mul]; unfold smb_hX; rw [abs_of_pos (mul_pos (by positivity) (smb_O3_pos y))]
  have d := smb_DD_hX A hs (w := w) (b := 2) (by norm_num) w0 fun x => (w1 x).trans (smb_Om2 x)
  calc _ ≤ a ^ 3 * ∑ z, w z * (a ^ 2 * (∑ u, ∑ v, |F.kk a z u| * F.G2 a t u v * (smb_c10 k * (a ^ 3 * F.O3 a v))) + ∑ y, |F.DD a z y| * smb_hX F a y) := by
        gcongr with z _
        · exact w0 z
        · exact e z
    _ = smb_c10 k * a ^ 8 * (∑ u, ∑ v, (∑ z, w z * |F.kk a z u|) * F.G2 a t u v * F.O3 a v) + a ^ 3 * ∑ z, w z * ∑ y, |F.DD a z y| * smb_hX F a y := by
        have e1 : ∑ u, ∑ v, (∑ z, w z * |F.kk a z u|) * F.G2 a t u v * F.O3 a v = ∑ z, ∑ u, ∑ v, w z * |F.kk a z u| * F.G2 a t u v * F.O3 a v := by
          simp only [sum_mul]
          rw [sum_comm (s := (univ : Finset (F.Site a))) (f := fun z u => ∑ v, w z * |F.kk a z u| * F.G2 a t u v * F.O3 a v)]
          exact sum_congr rfl fun u _ => sum_comm
        rw [e1]
        simp only [mul_add, sum_add_distrib]
        congr 1
        simp only [mul_sum]
        exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    _ ≤ smb_c10 k * a ^ 8 * (∑ u, ∑ v, (2049 * smb_c10 k * W u) * F.G2 a t u v * F.O3 a v) + 2 * (40000 * (81 * k ^ 5)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (by positivity)) d
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (col u) (G0 u v)) (smb_O3_pos v).le
    _ = _ := by
        congr 1
        unfold sm_Fam.GG; simp only [mul_sum]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [abs_of_nonneg (W0 u), abs_of_pos (smb_O3_pos v)]; ring
end Rg
