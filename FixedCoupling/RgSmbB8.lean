import FixedCoupling.RgSmbA26
/-!
# P5, part 8: the kernel `GGk` as a bilinear form: symmetry, Cauchy and Schwarz, superpositions; `a²Q(s) ≤ C s⁶` from Prop. D
-/
open MeasureTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- Cauchy and Schwarz for a positive semidefinite form. -/
lemma smb_pcs {V : Type*} [Fintype V] {G : V → V → ℝ} (sG : ∀ x y, G x y = G y x) (psd : ∀ h : V → ℝ, 0 ≤ ∑ x, ∑ y, h x * G x y * h y) (f g : V → ℝ) :
    |∑ x, ∑ y, f x * G x y * g y| ≤ √(∑ x, ∑ y, f x * G x y * f y) * √(∑ x, ∑ y, g x * G x y * g y) := by
  set A := ∑ x, ∑ y, f x * G x y * f y
  set B := ∑ x, ∑ y, g x * G x y * g y
  set D := ∑ x, ∑ y, f x * G x y * g y with hD
  have hD' : ∑ x, ∑ y, g x * G x y * f y = D := by
    rw [hD, sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [sG y x]; ring
  have q : ∀ r : ℝ, 0 ≤ A * (r * r) + 2 * D * r + B := fun r => by
    have h := psd fun x => r * f x + g x
    have e : ∑ x, ∑ y, (r * f x + g x) * G x y * (r * f y + g y) = r * r * A + r * D + r * (∑ x, ∑ y, g x * G x y * f y) + B := by
      simp only [A, B, hD, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [e, hD'] at h; linarith
  have d := discrim_le_zero q
  unfold discrim at d
  rw [← Real.sqrt_mul (psd f), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

lemma smb_G2_symm (x y : F.Site a) : F.G2 a t x y = F.G2 a t y x := by unfold sm_Fam.G2; simp only [mul_comm]

lemma smb_GGk_symm (hD : (F.DD a).PosSemidef) (h h' : F.Site a → ℝ) : F.GGk a t h h' = F.GGk a t h' h := by
  have sD : ∀ x y, F.DD a x y = F.DD a y x := fun x y => by have := hD.1.apply y x; simpa using this
  have e1 : ∑ u, ∑ v, |F.kf a h u| * F.G2 a t u v * |F.kf a h' v| = ∑ u, ∑ v, |F.kf a h' u| * F.G2 a t u v * |F.kf a h v| := by
    rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [smb_G2_symm v u]; ring
  have e2 : ∑ x, ∑ y, h x * F.DD a x y * h' y = ∑ x, ∑ y, h' x * F.DD a x y * h y := by
    rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [sD v u]; ring
  unfold sm_Fam.GGk; rw [e1, e2]

/-- **Cauchy and Schwarz for `GGk`.** -/
theorem smb_GGk_cs (B : sm_Base F) (r0 : 0 ≤ F.ra a) (hD : (F.DD a).PosSemidef) (h h' : F.Site a → ℝ) : F.GGk a t h h' ≤ √(F.GGk a t h h) * √(F.GGk a t h' h') := by
  have sD : ∀ x y, F.DD a x y = F.DD a y x := fun x y => by have := hD.1.apply y x; simpa using this
  have pD : ∀ h : F.Site a → ℝ, 0 ≤ ∑ x, ∑ y, h x * F.DD a x y * h y := fun h => by
    have := hD.dotProduct_mulVec_nonneg h
    simp only [star_trivial] at this
    refine this.trans (le_of_eq ?_)
    unfold dotProduct Matrix.mulVec dotProduct
    exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have c1 := (le_abs_self _).trans (smb_pcs (G := F.G2 a t) smb_G2_symm (smb_psd B r0) (fun u => |F.kf a h u|) fun u => |F.kf a h' u|)
  have c2 := smb_pcs sD pD h h'
  unfold sm_Fam.GGk
  rw [abs_of_nonneg (pD h), abs_of_nonneg (pD h')]
  have n1 := smb_psd B (t := t) r0 fun u => |F.kf a h u|
  have n2 := smb_psd B (t := t) r0 fun u => |F.kf a h' u|
  have n3 := pD h; have n4 := pD h'
  set A := ∑ u, ∑ v, |F.kf a h u| * F.G2 a t u v * |F.kf a h v|
  set A' := ∑ u, ∑ v, |F.kf a h' u| * F.G2 a t u v * |F.kf a h' v|
  set E := ∑ x, ∑ y, h x * F.DD a x y * h y
  set E' := ∑ x, ∑ y, h' x * F.DD a x y * h' y
  calc _ ≤ a ^ 2 * (√A * √A') + √E * √E' := add_le_add (mul_le_mul_of_nonneg_left c1 (sq_nonneg a)) c2
    _ = √(a ^ 2 * A) * √(a ^ 2 * A') + √E * √E' := by
        have e : a ^ 2 = √(a ^ 2) * √(a ^ 2) := (Real.mul_self_sqrt (sq_nonneg a)).symm
        rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_mul (sq_nonneg a)]
        linear_combination (√A * √A') * e
    _ ≤ _ := by
        rw [← Real.sqrt_mul (add_nonneg (mul_nonneg (sq_nonneg a) n1) n3)]
        refine Real.le_sqrt_of_sq_le ?_
        have m1 : 0 ≤ a ^ 2 * A := mul_nonneg (sq_nonneg a) n1
        have m2 : 0 ≤ a ^ 2 * A' := mul_nonneg (sq_nonneg a) n2
        nlinarith [sq_nonneg (√(a ^ 2 * A) * √E' - √(a ^ 2 * A') * √E), Real.sq_sqrt m1, Real.sq_sqrt m2, Real.sq_sqrt n3, Real.sq_sqrt n4,
          mul_pow (√(a ^ 2 * A)) (√(a ^ 2 * A')) 2, mul_pow √E √E' 2, mul_pow (√(a ^ 2 * A)) √E' 2, mul_pow (√(a ^ 2 * A')) √E 2]

/-- **Superpositions.** -/
theorem smb_GGk_sup (B : sm_Base F) (r0 : 0 ≤ F.ra a) {X : Type*} [Fintype X] (c : X → ℝ) (e : X → F.Site a → ℝ) (h' : F.Site a → ℝ) :
    F.GGk a t (fun x => ∑ i, c i * e i x) h' ≤ ∑ i, |c i| * F.GGk a t (e i) h' := by
  have k1 : ∀ u, F.kf a (fun x => ∑ i, c i * e i x) u = ∑ i, c i * F.kf a (e i) u := fun u => by
    unfold sm_Fam.kf; simp only [sum_mul, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
  have h1 : ∑ u, ∑ v, |F.kf a (fun x => ∑ i, c i * e i x) u| * F.G2 a t u v * |F.kf a h' v| ≤ ∑ i, |c i| * ∑ u, ∑ v, |F.kf a (e i) u| * F.G2 a t u v * |F.kf a h' v| := by
    have e1 : ∑ i, |c i| * ∑ u, ∑ v, |F.kf a (e i) u| * F.G2 a t u v * |F.kf a h' v| = ∑ u, ∑ v, (∑ i, |c i| * |F.kf a (e i) u|) * F.G2 a t u v * |F.kf a h' v| := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring
    rw [e1]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sm_G2_nn B r0 u v)) (abs_nonneg _)
    rw [k1]; exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => abs_mul _ _))
  have h2 : |∑ x, ∑ y, (∑ i, c i * e i x) * F.DD a x y * h' y| ≤ ∑ i, |c i| * |∑ x, ∑ y, e i x * F.DD a x y * h' y| := by
    have e2 : ∑ x, ∑ y, (∑ i, c i * e i x) * F.DD a x y * h' y = ∑ i, c i * ∑ x, ∑ y, e i x * F.DD a x y * h' y := by
      simp only [mul_sum, sum_mul]
      symm; rw [sum_comm]; refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ring
    rw [e2]; exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => abs_mul _ _))
  unfold sm_Fam.GGk
  calc _ ≤ a ^ 2 * (∑ i, |c i| * ∑ u, ∑ v, |F.kf a (e i) u| * F.G2 a t u v * |F.kf a h' v|) + ∑ i, |c i| * |∑ x, ∑ y, e i x * F.DD a x y * h' y| :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg a)) h2
    _ = _ := by rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

lemma smb_GGk_smul (c : ℝ) (h h' : F.Site a → ℝ) : F.GGk a t (fun x => c * h x) h' = |c| * F.GGk a t h h' := by
  have k1 : ∀ u, F.kf a (fun x => c * h x) u = c * F.kf a h u := fun u => by unfold sm_Fam.kf; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  have e : ∑ x, ∑ y, c * h x * F.DD a x y * h' y = c * ∑ x, ∑ y, h x * F.DD a x y * h' y := by simp only [mul_sum]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have e' : ∑ u, ∑ v, |F.kf a (fun x => c * h x) u| * F.G2 a t u v * |F.kf a h' v| = |c| * ∑ u, ∑ v, |F.kf a h u| * F.G2 a t u v * |F.kf a h' v| := by
    simp only [mul_sum, k1, abs_mul]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  unfold sm_Fam.GGk
  rw [e, e', abs_mul]; ring

/-- **`a² Q(s) ≤ C s⁶` on the path, from Prop. D.** -/
theorem smb_Qs (B : sm_Base F) (D : sm_Dict F) {K : ℝ} (HD : sm_D F K) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t, F.Path K a t → a ^ 2 * smb_Q F a t (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6 := by
  obtain ⟨k, hA⟩ := smb_at_ev B D
  obtain ⟨C, hC⟩ := HD
  refine ⟨256 * 16 ^ 8 * |C| + 1, by positivity, ?_⟩
  filter_upwards [hA, hC, smb_sz B] with a A hC Z t ht
  have a0 := Z.a0
  have A := A t ht.1
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  have Le : F.Li a = a * smb_s F a := by unfold sm_Fam.Li smb_s; push_cast; rfl
  have La : F.Lam a = (a * smb_s F a)⁻¹ := by unfold sm_Fam.Lam; rw [Le]
  set r := smb_s F a / 4 with hr
  have r1 : (r : ℝ) ≤ smb_s F a := by exact_mod_cast Nat.div_le_self _ _
  have r2 : (smb_s F a : ℝ) ≤ 4 * (r + 1) := by have : smb_s F a ≤ 4 * (r + 1) := by omega
                                                exact_mod_cast this
  have r3 : 4 * r ≤ smb_s F a := by omega
  have sd := A.sd r (by nlinarith [Z.hs])
  have q := smb_Qscale (R := smb_s F a) B A.O sd
  have Q0 := smb_Q_nn B (t := t) (by linarith [A.O.r1]) r
  set c := F.Lam a ^ 4 with hc
  have c0 : 0 < c := by rw [hc, La]; positivity
  have h1 := hC t ht (0 : F.Site a) (fun y => c * if y ∈ smb_cu (0 : F.Site a) r then 1 else 0) fun y => ⟨by
      by_cases h : y ∈ smb_cu (0 : F.Site a) r <;> simp [h, abs_of_pos c0, c0.le], fun hy => by
      have h : y ∈ smb_cu (0 : F.Site a) r := by by_contra h; simp [h] at hy
      unfold sm_Fam.dst; rw [Le]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (smb_len_cu h).trans r3) a0.le⟩
  have h2 : F.GG a t (fun y => c * if y ∈ smb_cu (0 : F.Site a) r then 1 else 0) (fun y => c * if y ∈ smb_cu (0 : F.Site a) r then 1 else 0) = c ^ 2 * (a ^ 8 * smb_Q F a t r) := by
    rw [← smb_GG_cu B r]
    unfold sm_Fam.GG
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos c0]; ring
  rw [h2] at h1
  have h4 : (2 * ((smb_s F a : ℝ) + r) + 1) / (r + 1) ≤ 16 := by rw [div_le_iff₀ (by positivity)]; linarith
  have q' : smb_Q F a t (smb_s F a) ≤ 256 * 16 ^ 8 * smb_Q F a t r := q.trans (mul_le_mul_of_nonneg_right (by gcongr) Q0)
  have h5 : a ^ 2 * smb_Q F a t r ≤ |C| * (smb_s F a : ℝ) ^ 6 := by
    have h6 : c ^ 2 * (a ^ 8 * smb_Q F a t r) ≤ |C| * F.Lam a ^ 2 := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
    rw [hc, La] at h6
    have p : 0 < (a * smb_s F a : ℝ) ^ 8 * (a ^ 6)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left h6 p.le
    calc _ = (a * smb_s F a : ℝ) ^ 8 * (a ^ 6)⁻¹ * (((a * smb_s F a : ℝ)⁻¹ ^ 4) ^ 2 * (a ^ 8 * smb_Q F a t r)) := by field_simp
      _ ≤ _ := this
      _ = _ := by field_simp
  calc _ ≤ a ^ 2 * (256 * 16 ^ 8 * smb_Q F a t r) := mul_le_mul_of_nonneg_left q' (sq_nonneg a)
    _ = 256 * 16 ^ 8 * (a ^ 2 * smb_Q F a t r) := by ring
    _ ≤ 256 * 16 ^ 8 * (|C| * (smb_s F a : ℝ) ^ 6) := by gcongr
    _ ≤ _ := by nlinarith [pow_pos s0 6]
end Rg
