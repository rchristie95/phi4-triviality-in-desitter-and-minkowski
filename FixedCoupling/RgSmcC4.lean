import FixedCoupling.RgSmcC3
import FixedCoupling.RgSmbB21
import FixedCoupling.RgSmbB13
/-!
# Prop. A, part C4: letters `λ_z` (local linear forms at `z`, as `S^{|β|}∇^βχ(z)`): size, and the sum of `K(λ_z, X)` against a weight
-/
open MeasureTheory Filter Topology Finset FlatTriviality Matrix
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- A family of local letters, normalised to the size of `χ(z)`. -/
structure smc_Le (F : sm_Fam) (a c : ℝ) (r : ℕ) (e : F.Site a → F.Site a → ℝ) : Prop where
  k1 : ∀ z u, |F.kf a (e z) u| ≤ c / (smb_s F a : ℝ) ^ 4
  k2 : ∀ z u, F.kf a (e z) u ≠ 0 → u ∈ smb_cu z (r * smb_s F a)
  d1 : ∀ z y, |∑ x, e z x * F.DD a x y| ≤ c / (smb_s F a : ℝ) ^ 2
  d2 : ∀ z y, ∑ x, e z x * F.DD a x y ≠ 0 → y ∈ smb_cu z (r * smb_s F a)
  d3 : ∀ z, |∑ x, ∑ y, e z x * F.DD a x y * e z y| ≤ c / (smb_s F a : ℝ) ^ 2

/-- Size. -/
theorem smc_Le_sz (B : sm_Base F) (A : smb_At F a t k) (hs : a * smb_s F a ≤ 1) {c C : ℝ} {r : ℕ} (c0 : 0 ≤ c) (C0 : 0 ≤ C) (hQ : a ^ 2 * smb_Q F a t (smb_s F a) ≤ C * (smb_s F a : ℝ) ^ 6) {e : F.Site a → F.Site a → ℝ} (H : smc_Le F a c r e) (z : F.Site a) :
    F.GGk a t (e z) (e z) ≤ (256 * (c * (2 * (r + 1) + 1) ^ 4) ^ 2 * C + c) / (smb_s F a : ℝ) ^ 2 := by
  have a0 := A.O.a0
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast A.K.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  set s := smb_s F a with hsd
  have Q0 := smb_Q_nn B (t := t) (by linarith [A.O.r1]) s
  have h1 := smb_ball B A.O (f := F.kf a (e z)) (c := c / (s : ℝ) ^ 4) (by positivity) (x := z) (R := r * s) (r := s) (A.sd s (by linarith)) (H.k1 z) (H.k2 z)
  have h4 : (2 * (((r * s : ℕ) : ℝ) + s) + 1) / (s + 1) ≤ 2 * (r + 1) + 1 := by
    rw [div_le_iff₀ (by positivity)]; push_cast
    have : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith [mul_nonneg this s0.le]
  have h5 : a ^ 2 * (∑ u, ∑ v, |F.kf a (e z) u| * F.G2 a t u v * |F.kf a (e z) v|) ≤ 256 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * (C * (s : ℝ) ^ 6) := by
    have h6 : (∑ u, ∑ v, |F.kf a (e z) u| * F.G2 a t u v * |F.kf a (e z) v|) ≤ 256 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * smb_Q F a t s := by
      have h7 : F.GG a t (F.kf a (e z)) (F.kf a (e z)) ≤ a ^ 8 * (256 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * smb_Q F a t s) := by
        refine h1.trans ?_
        calc _ ≤ 256 * a ^ 8 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * smb_Q F a t s := by gcongr
          _ = _ := by ring
      unfold sm_Fam.GG at h7
      exact le_of_mul_le_mul_left h7 (by positivity)
    calc _ ≤ a ^ 2 * (256 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * smb_Q F a t s) := mul_le_mul_of_nonneg_left h6 (sq_nonneg a)
      _ = 256 * (c / (s : ℝ) ^ 4 * (2 * (r + 1) + 1) ^ 4) ^ 2 * (a ^ 2 * smb_Q F a t s) := by ring
      _ ≤ _ := by gcongr
  unfold sm_Fam.GGk
  refine (add_le_add h5 (H.d3 z)).trans (le_of_eq ?_)
  rw [← hsd]; field_simp

lemma smc_near2 (x : F.Site a) (s1 : 1 ≤ smb_s F a) (r : ℕ) : ((smb_cu x (r * smb_s F a)).card : ℝ) ≤ 81 * ((r : ℝ) + 1) ^ 4 * (smb_s F a : ℝ) ^ 4 := by
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast s1
  refine (smb_cu_cardx x _).trans ?_
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  calc _ ≤ (3 * ((r : ℝ) + 1) * smb_s F a) ^ 4 := by
        push_cast; refine pow_le_pow_left₀ (by positivity) ?_ 4
        nlinarith [mul_nonneg r0 (by linarith : (0 : ℝ) ≤ smb_s F a)]
    _ = _ := by ring

/-- **Summation against a weight.** -/
theorem smc_Le_sum (B : sm_Base F) (A : smb_At F a t k) (hr : a * (k * smb_s F a) ≤ 8) (hs : a * smb_s F a ≤ 1) {c : ℝ} {r : ℕ} (c0 : 0 ≤ c) {e : F.Site a → F.Site a → ℝ} (H : smc_Le F a c r e)
    {w W : F.Site a → ℝ} {b : ℝ} (b0 : 0 ≤ b) (w0 : ∀ z, 0 ≤ w z) (wb : ∀ z, w z ≤ b) (W0 : ∀ u, 0 ≤ W u) (hw : ∀ z u, u ∈ smb_cu z (r * smb_s F a) → w z ≤ W u) :
    a ^ 3 * ∑ z, w z * F.GGk a t (e z) (smb_hX F a) ≤ 81 * ((r : ℝ) + 1) ^ 4 * c * smb_c10 k * F.GG a t W (F.O3 a) + b * (40000 * (81 * ((r : ℝ) + 1) ^ 4 * c)) := by
  have a0 := A.O.a0
  have r0 : 0 ≤ F.ra a := by linarith [A.O.r1]
  have G0 := sm_G2_nn B (t := t) r0
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  have c1 : 0 ≤ smb_c10 k := by linarith [smb_c10_1 A.K.k1]
  have hp : ∀ y, 0 ≤ smb_hX F a y := fun y => mul_nonneg (by positivity) (smb_O3_pos y).le
  obtain ⟨_, kc⟩ := smb_ksum (K := fun z u => F.kf a (e z) u) H.k1 H.k2 (A := 81 * ((r : ℝ) + 1) ^ 4 * c) fun x => (mul_le_mul_of_nonneg_right (smc_near2 x A.K.s1 r) (by positivity)).trans (le_of_eq (by field_simp))
  obtain ⟨_, dc⟩ := smb_ksum (K := fun z y => ∑ x, e z x * F.DD a x y) H.d1 H.d2 (A := 81 * ((r : ℝ) + 1) ^ 4 * c * (smb_s F a : ℝ) ^ 2) fun x => (mul_le_mul_of_nonneg_right (smc_near2 x A.K.s1 r) (by positivity)).trans (le_of_eq (by field_simp))
  have col : ∀ u, ∑ z, w z * |F.kf a (e z) u| ≤ 81 * ((r : ℝ) + 1) ^ 4 * c * W u := fun u => by
    calc _ ≤ ∑ z, W u * |F.kf a (e z) u| := sum_le_sum fun z _ => by
          by_cases h0 : F.kf a (e z) u = 0
          · rw [h0]; simp
          · exact mul_le_mul_of_nonneg_right (hw z u (H.k2 z u h0)) (abs_nonneg _)
      _ ≤ W u * (81 * ((r : ℝ) + 1) ^ 4 * c) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (kc u) (W0 u)
      _ = _ := mul_comm _ _
  have e1 : ∀ z, F.GGk a t (e z) (smb_hX F a) ≤ a ^ 2 * (∑ u, ∑ v, |F.kf a (e z) u| * F.G2 a t u v * (smb_c10 k * (a ^ 3 * F.O3 a v))) + ∑ y, |∑ x, e z x * F.DD a x y| * smb_hX F a y := fun z => by
    unfold sm_Fam.GGk
    refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (smb_kf_hX A hr v) (mul_nonneg (abs_nonneg _) (G0 u v))) (by positivity)) ?_
    have : ∑ x, ∑ y, e z x * F.DD a x y * smb_hX F a y = ∑ y, (∑ x, e z x * F.DD a x y) * smb_hX F a y := by
      rw [sum_comm]; exact sum_congr rfl fun y _ => by rw [sum_mul]
    rw [this]
    exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hp y)]))
  have d : a ^ 3 * ∑ z, w z * ∑ y, |∑ x, e z x * F.DD a x y| * smb_hX F a y ≤ b * (40000 * (81 * ((r : ℝ) + 1) ^ 4 * c)) := by
    calc _ ≤ a ^ 3 * ∑ z, b * ∑ y, |∑ x, e z x * F.DD a x y| * smb_hX F a y := by
          gcongr with z _
          · exact sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (hp y)
          · exact wb z
      _ = a ^ 3 * b * ∑ y, smb_hX F a y * ∑ z, |∑ x, e z x * F.DD a x y| := by
          rw [← mul_sum, sum_comm, mul_assoc]; simp only [mul_sum]
          exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
      _ ≤ a ^ 3 * b * ∑ y, smb_hX F a y * (81 * ((r : ℝ) + 1) ^ 4 * c * (smb_s F a : ℝ) ^ 2) := by
          gcongr with y _
          · exact hp y
          · exact dc y
      _ = b * (81 * ((r : ℝ) + 1) ^ 4 * c) * (a * smb_s F a) ^ 2 * (a ^ 4 * ∑ y, F.O3 a y) := by
          rw [← sum_mul]; unfold smb_hX; rw [← mul_sum]; ring
      _ ≤ b * (81 * ((r : ℝ) + 1) ^ 4 * c) * 1 * (a ^ 4 * (40000 / a ^ 4)) := by
          gcongr
          · exact mul_nonneg (by positivity) (sum_nonneg fun y _ => (smb_O3_pos y).le)
          · exact pow_le_one₀ (by positivity) hs
          · exact smb_O3_sum a0 A.a1
      _ = _ := by field_simp
  calc _ ≤ a ^ 3 * ∑ z, w z * (a ^ 2 * (∑ u, ∑ v, |F.kf a (e z) u| * F.G2 a t u v * (smb_c10 k * (a ^ 3 * F.O3 a v))) + ∑ y, |∑ x, e z x * F.DD a x y| * smb_hX F a y) := by
        gcongr with z _
        · exact w0 z
        · exact e1 z
    _ = smb_c10 k * a ^ 8 * (∑ u, ∑ v, (∑ z, w z * |F.kf a (e z) u|) * F.G2 a t u v * F.O3 a v) + a ^ 3 * ∑ z, w z * ∑ y, |∑ x, e z x * F.DD a x y| * smb_hX F a y := by
        have e2 : ∑ u, ∑ v, (∑ z, w z * |F.kf a (e z) u|) * F.G2 a t u v * F.O3 a v = ∑ z, ∑ u, ∑ v, w z * |F.kf a (e z) u| * F.G2 a t u v * F.O3 a v := by
          simp only [sum_mul]
          rw [sum_comm (s := (univ : Finset (F.Site a))) (f := fun z u => ∑ v, w z * |F.kf a (e z) u| * F.G2 a t u v * F.O3 a v)]
          exact sum_congr rfl fun u _ => sum_comm
        rw [e2]
        simp only [mul_add, sum_add_distrib]
        congr 1
        simp only [mul_sum]
        exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    _ ≤ smb_c10 k * a ^ 8 * (∑ u, ∑ v, (81 * ((r : ℝ) + 1) ^ 4 * c * W u) * F.G2 a t u v * F.O3 a v) + b * (40000 * (81 * ((r : ℝ) + 1) ^ 4 * c)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (by positivity)) d
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (col u) (G0 u v)) (smb_O3_pos v).le
    _ = _ := by
        congr 1
        unfold sm_Fam.GG; simp only [mul_sum]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [abs_of_nonneg (W0 u), abs_of_pos (smb_O3_pos v)]; ring

/-- The differences `S^n ∇^w χ(z)` are letters. -/
theorem smc_Le_dw {C : ℝ} (C0 : 0 ≤ C) (K : smb_Kn F a k) (hD : (F.DD a).PosSemidef) {P : ℕ}
    (kd : ∀ n ≤ P, ∀ n' ≤ P, ∀ (w : Fin n → Fin 4 × Bool) (w' : Fin n' → Fin 4 × Bool) (x y : F.Site a),
      |norm_diffs w (fun z => F.kk a z y) x| ≤ C / (smb_s F a : ℝ) ^ (4 + n) ∧ |norm_diffs w (fun z => norm_diffs w' (F.DD a z) y) x| ≤ C / (smb_s F a : ℝ) ^ (2 + n + n'))
    {n : ℕ} (hn : n ≤ P) (w : Fin n → Fin 4 × Bool) : smc_Le F a C (k + P) fun z x => (smb_s F a : ℝ) ^ n * smb_dw w z x := by
  have s1 : (1 : ℝ) ≤ smb_s F a := by exact_mod_cast K.s1
  have s0 : (0 : ℝ) < smb_s F a := by linarith
  have cu : ∀ {z u v : F.Site a}, v ∈ smb_cu z n → u ∈ smb_cu v (k * smb_s F a) → u ∈ smb_cu z ((k + P) * smb_s F a) := fun h1 h2 => smb_cu_mono (by have := K.s1; nlinarith) (smb_cu_tri h1 h2)
  have ek : ∀ z u, F.kf a (fun x => (smb_s F a : ℝ) ^ n * smb_dw w z x) u = (smb_s F a : ℝ) ^ n * norm_diffs w (fun x => F.kk a x u) z := fun z u => by
    rw [smb_dw_eq w (fun x => F.kk a x u) z, mul_sum]; unfold sm_Fam.kf; exact sum_congr rfl fun x _ => by ring
  have ed : ∀ z y, ∑ x, (smb_s F a : ℝ) ^ n * smb_dw w z x * F.DD a x y = (smb_s F a : ℝ) ^ n * norm_diffs w (fun x => F.DD a x y) z := fun z y => by
    rw [smb_dw_eq w (fun x => F.DD a x y) z, mul_sum]; exact sum_congr rfl fun x _ => by ring
  refine ⟨fun z u => ?_, fun z u h => ?_, fun z y => ?_, fun z y h => ?_, fun z => ?_⟩
  · rw [ek, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (smb_s F a : ℝ) ^ n * (C / (smb_s F a : ℝ) ^ (4 + n)) := mul_le_mul_of_nonneg_left (kd n hn n hn w w z u).1 (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  · rw [ek] at h
    obtain ⟨v, hv, h2⟩ := smb_diffs_loc w _ z (right_ne_zero_of_mul h)
    exact cu hv (K.ks v u h2)
  · rw [ed, abs_mul, abs_of_pos (by positivity)]
    have h := (kd n hn 0 (Nat.zero_le _) w Fin.elim0 z y).2
    have e0 : (fun z => norm_diffs (Fin.elim0 : Fin 0 → Fin 4 × Bool) (F.DD a z) y) = fun x => F.DD a x y := by funext x; simp [norm_diffs]
    rw [e0] at h
    calc _ ≤ (smb_s F a : ℝ) ^ n * (C / (smb_s F a : ℝ) ^ (2 + n + 0)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [add_zero, pow_add]; field_simp
  · rw [ed] at h
    obtain ⟨v, hv, h2⟩ := smb_diffs_loc w _ z (right_ne_zero_of_mul h)
    exact cu hv (K.ds v y h2)
  · have h := (kd n hn n hn w w z z).2
    have e : ∑ x, ∑ y, (smb_s F a : ℝ) ^ n * smb_dw w z x * F.DD a x y * ((smb_s F a : ℝ) ^ n * smb_dw w z y) = (smb_s F a : ℝ) ^ n * (smb_s F a : ℝ) ^ n * norm_diffs w (fun x => norm_diffs w (F.DD a x) z) z := by
      rw [smb_dw_eq w (fun x => norm_diffs w (F.DD a x) z) z, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [smb_dw_eq w (F.DD a x) z, mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (smb_s F a : ℝ) ^ n * (smb_s F a : ℝ) ^ n * (C / (smb_s F a : ℝ) ^ (2 + n + n)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [pow_add, pow_add]; field_simp

/-- `χ(z)` itself. -/
theorem smc_Le_dl (K : smb_Kn F a k) (hD : (F.DD a).PosSemidef) : smc_Le F a k k (smb_dl (F := F) (a := a)) := by
  have ek : ∀ z u, F.kf a (smb_dl z) u = F.kk a z u := fun z u => by unfold sm_Fam.kf smb_dl; simp [Pi.single_apply]
  have ed : ∀ z y, ∑ x, smb_dl z x * F.DD a x y = F.DD a z y := fun z y => by unfold smb_dl; simp [Pi.single_apply]
  refine ⟨fun z u => ?_, fun z u h => ?_, fun z y => ?_, fun z y h => ?_, fun z => ?_⟩
  · rw [ek]; exact K.kb z u
  · rw [ek] at h; exact K.ks z u h
  · rw [ed]; exact K.db z y
  · rw [ed] at h; exact K.ds z y h
  · have : ∑ x, ∑ y, smb_dl z x * F.DD a x y * smb_dl z y = F.DD a z z := by
      rw [sum_comm]; simp only [← sum_mul, ed]; unfold smb_dl; simp [Pi.single_apply]
    rw [this]; exact K.db z z
end Rg
