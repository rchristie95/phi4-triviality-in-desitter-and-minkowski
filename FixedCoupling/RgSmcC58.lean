import FixedCoupling.RgSmcC35
import FixedCoupling.RgSmcC40
/-!
# The other modes, part C58: test weights `f` that vary slowly; `𝔨ᵀ(a³f) - a³f` has small variance
-/
open MeasureTheory Filter Topology Finset FlatTriviality
open scoped Nat
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k Pl : ℕ} {K0 : ℝ}

/-- `f = O(Ω³)` varies slowly. -/
def smc_slo (F : sm_Fam) (a c : ℝ) (f : F.Site a → ℝ) : Prop := (∀ y, |f y| ≤ c * F.O3 a y) ∧
  ∀ y, |F.kf a (fun x => a ^ 3 * f x) y - a ^ 3 * f y| ≤ a ^ 3 * (c * ((a * smb_s F a) ^ 2 * F.O3 a y + if F.side a / 16 < F.nr a y then F.O3 a y else 0))

lemma smc_kf_sum {ι : Type*} (s : Finset ι) (f : ι → F.Site a → ℝ) (y : F.Site a) : F.kf a (fun x => ∑ j ∈ s, f j x) y = ∑ j ∈ s, F.kf a (f j) y := by
  unfold sm_Fam.kf; simp only [sum_mul]; exact sum_comm

lemma smc_sl_sum {ι : Type*} (s : Finset ι) {f : ι → F.Site a → ℝ} {c : ℝ} (h : ∀ j ∈ s, smc_slo F a c (f j)) : smc_slo F a (#s * c) fun x => ∑ j ∈ s, f j x := by
  constructor
  · intro y
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => (h j hj).1 y).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul, mul_assoc]
  · intro y
    have e : (fun x => a ^ 3 * ∑ j ∈ s, f j x) = fun x => ∑ j ∈ s, a ^ 3 * f j x := funext fun x => mul_sum _ _ _
    rw [e, smc_kf_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => (h j hj).2 y).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul]; ring
lemma smc_sl_mono {f : F.Site a → ℝ} {c c' : ℝ} (h : smc_slo F a c f) (cc : c ≤ c') (a0 : 0 < a) : smc_slo F a c' f := by
  have o := fun y : F.Site a => (smb_O3_pos y).le
  refine ⟨fun y => (h.1 y).trans (mul_le_mul_of_nonneg_right cc (o y)), fun y => (h.2 y).trans ?_⟩
  have := o y
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cc ?_) (by positivity)
  split_ifs <;> positivity
lemma smc_sl_smul {f : F.Site a → ℝ} {c s : ℝ} (h : smc_slo F a c f) (s1 : |s| ≤ 1) : smc_slo F a c fun y => s * f y := by
  constructor
  · intro y; rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) s1).trans (h.1 y)
  · intro y
    have e : F.kf a (fun x => a ^ 3 * (s * f x)) y - a ^ 3 * (s * f y) = s * (F.kf a (fun x => a ^ 3 * f x) y - a ^ 3 * f y) := by
      have : F.kf a (fun x => a ^ 3 * (s * f x)) y = s * F.kf a (fun x => a ^ 3 * f x) y := by
        unfold sm_Fam.kf; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      rw [this]; ring
    rw [e, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) s1).trans (h.2 y)

lemma smc_nsc (A : smb_At F a t k) (hr : a * (k * smb_s F a) ≤ 8) {h : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hf : ∀ y, |h y| ≤ c * smb_hX F a y) : |∑ x, ∑ y, h x * F.DD a x y * h y| ≤ c ^ 2 * (81 * k ^ 5 * 2049 ^ 3 * 8 * 40000 * (a * smb_s F a) ^ 2) := by
  have a0 := A.O.a0
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  have hh : ∀ x, 0 ≤ smb_hX F a x := fun x => mul_nonneg (by positivity) (smb_O3_pos x).le
  have O8 : ∀ x : F.Site a, F.O3 a x ≤ 8 := fun x => by unfold sm_Fam.O3; have := pow_le_pow_left₀ (smb_Om_pos x).le (smb_Om2 x) 3; norm_num at this; exact this
  have row : ∀ x, ∑ y, |F.DD a x y| * smb_hX F a y ≤ 81 * k ^ 5 * (smb_s F a) ^ 2 * (a ^ 3 * (2049 ^ 3 * F.O3 a x)) := fun x => by
    classical
    have h1 : ∀ y, |F.DD a x y| * smb_hX F a y ≤ if y ∈ smb_cu x (k * smb_s F a) then k / (smb_s F a : ℝ) ^ 2 * (a ^ 3 * (2049 ^ 3 * F.O3 a x)) else 0 := fun y => by
      split_ifs with h
      · refine mul_le_mul (A.K.db x y) ?_ (hh y) (by positivity)
        have h2 := pow_le_pow_left₀ (smb_Om_pos y).le (smb_Om_slow a0 (by push_cast; exact hr) (smb_cu_symm.1 h)) 3
        rw [mul_pow] at h2
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      · have : F.DD a x y = 0 := by by_contra e; exact h (A.K.ds x y e)
        rw [this, abs_zero, zero_mul]
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    have o := (smb_O3_pos (F := F) x).le
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    calc _ ≤ 81 * k ^ 4 * (smb_s F a : ℝ) ^ 4 * (k / (smb_s F a : ℝ) ^ 2 * (a ^ 3 * (2049 ^ 3 * F.O3 a x))) := by
          refine mul_le_mul_of_nonneg_right (smb_near x A.K.k1 A.K.s1) (by positivity)
      _ = _ := by field_simp
  have O34 := smb_O3_sum (F := F) a0 A.a1
  have r0 : ∀ x, 0 ≤ ∑ y, |F.DD a x y| * smb_hX F a y := fun x => sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (hh y)
  calc _ ≤ ∑ x, c ^ 2 * (smb_hX F a x * ∑ y, |F.DD a x y| * smb_hX F a y) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans ?_)
        rw [mul_sum, mul_sum]; refine sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_mul]
        calc _ ≤ c * smb_hX F a x * |F.DD a x y| * (c * smb_hX F a y) := by have := hh x; have := hh y; have := hf x; have := hf y; gcongr
          _ = _ := by ring
    _ = c ^ 2 * ∑ x, smb_hX F a x * ∑ y, |F.DD a x y| * smb_hX F a y := by rw [mul_sum]
    _ ≤ c ^ 2 * ∑ x, a ^ 3 * 8 * (81 * k ^ 5 * (smb_s F a) ^ 2 * (a ^ 3 * (2049 ^ 3 * F.O3 a x))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
        have o := (smb_O3_pos (F := F) x).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (O8 x) (by positivity)) (row x) (r0 x) (by positivity)
    _ = c ^ 2 * (81 * k ^ 5 * 2049 ^ 3 * 8 * (a ^ 6 * (smb_s F a) ^ 2) * ∑ x : F.Site a, F.O3 a x) := by congr 1; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ c ^ 2 * (81 * k ^ 5 * 2049 ^ 3 * 8 * (a ^ 6 * (smb_s F a) ^ 2) * (40000 / a ^ 4)) := by gcongr
    _ = _ := by field_simp

/-- `𝔨ᵀ(a³f)` for `f = O(Ω³)`, everywhere. -/
lemma smc_kfc (A : smb_At F a t k) (hr : a * (k * smb_s F a) ≤ 8) {f : F.Site a → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hf : ∀ y, |f y| ≤ c * F.O3 a y) (v : F.Site a) : |F.kf a (fun x => a ^ 3 * f x) v| ≤ c * smb_c10 k * (a ^ 3 * F.O3 a v) := by
  have a0 := A.O.a0
  unfold sm_Fam.kf
  have h : ∀ x, |a ^ 3 * f x * F.kk a x v| ≤ c * (a ^ 3 * (2049 ^ 3 * F.O3 a v)) * |F.kk a x v| := fun x => by
    by_cases h0 : F.kk a x v = 0
    · rw [h0]; simp
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]
    have := smb_Om_slow a0 (by push_cast; exact hr) (A.K.ks x v h0)
    have h3 : F.O3 a x ≤ 2049 ^ 3 * F.O3 a v := by
      unfold sm_Fam.O3; rw [← mul_pow]; exact pow_le_pow_left₀ (smb_Om_pos x).le this 3
    calc _ ≤ a ^ 3 * (c * (2049 ^ 3 * F.O3 a v)) := mul_le_mul_of_nonneg_left ((hf x).trans (mul_le_mul_of_nonneg_left h3 c0)) (by positivity)
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h x).trans ?_)
  rw [← mul_sum]
  have := smb_O3_pos (F := F) (a := a) v
  calc _ ≤ c * (a ^ 3 * (2049 ^ 3 * F.O3 a v)) * (81 * k ^ 5) := mul_le_mul_of_nonneg_left ((smb_kk_sum A.K).2 v) (by positivity)
    _ = _ := by unfold smb_c10; ring

/-- `Ω³ H∘st` varies slowly. -/
theorem smc_slH {H : R5 → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (F : sm_Fam) (K0 : ℝ) (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ {a t : ℝ} {Pl : ℕ}, smc_Yy F K0 k Pl a t → smc_slo F a c fun y => F.O3 a y * H (stereo (bx_torY a y)) := by
  obtain ⟨C, C0, hC⟩ := smc_Hu 3 hH
  have cc0 : 0 ≤ smb_c10 k := by unfold smb_c10; positivity
  refine ⟨C + 1000 * |K0| * (C * 512) + (C * smb_c10 k + C), by positivity, ?_⟩
  intro a t Pl Y
  have a0 := Y.a0; have K1 := Y.K1; have K00 : 0 ≤ K0 := by linarith
  have es : F.side a = a * ((F.L ^ F.N a : ℕ) : ℝ) := by unfold sm_Fam.side; push_cast; rfl
  have y256 : 256 ≤ F.side a := by
    have l1 := Y.Z.l1
    calc (256 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ bx_LL a ^ 2 := by gcongr
      _ ≤ bx_LL a ^ (F.pw + 3) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := Y.sd
  have hn : 12 ≤ F.L ^ F.N a := by
    have : (12 : ℝ) ≤ ((F.L ^ F.N a : ℕ) : ℝ) := by rw [es] at y256; have := Y.a4; nlinarith [(Nat.cast_nonneg (F.L ^ F.N a) : (0 : ℝ) ≤ _)]
    exact_mod_cast this
  have u := hC (F.L ^ F.N a) a a0 Y.a4 hn (by rw [← es]; linarith)
  have eu : ∀ y : F.Site a, smc_ut 3 H a y = F.O3 a y * H (stereo (bx_torY a y)) := fun y => rfl
  have o := fun y : F.Site a => smb_O3_pos y
  have ub : ∀ y : F.Site a, |F.O3 a y * H (stereo (bx_torY a y))| ≤ C * F.O3 a y := fun y => (u y).1
  have as0 : 0 ≤ (a * smb_s F a) ^ 2 := by positivity
  rw [abs_of_nonneg K00]
  have p1 : 0 ≤ 1000 * K0 * (C * 512) := by positivity
  have p2 : 0 ≤ C * smb_c10 k + C := by positivity
  constructor
  · intro y
    exact (ub y).trans (mul_le_mul_of_nonneg_right (by linarith) (o y).le)
  · intro y
    have oy := o y
    by_cases h : F.side a / 16 < F.nr a y
    · rw [ite_eq_left h]
      have h1 := smc_kfc Y.A Y.krs C0 ub y
      have h2 : |a ^ 3 * (F.O3 a y * H (stereo (bx_torY a y)))| ≤ a ^ 3 * (C * F.O3 a y) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]; exact mul_le_mul_of_nonneg_left (ub y) (by positivity)
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
      calc _ = a ^ 3 * ((C * smb_c10 k + C) * (0 + F.O3 a y)) := by ring
        _ ≤ _ := by exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith [mul_nonneg as0 oy.le]) (by linarith) (by positivity)) (by positivity)
    · rw [ite_eq_right h, add_zero]
      push Not at h
      rw [smc_kf_eq Y.B Y.ok a0 Y.tr, sub_sub_cancel_left, abs_neg]
      have oy' := smb_Om_pos (F := F) y
      have h := smc_W_slow (F := F) a0 Y.A.K.s1 K00 Y.W (f := smc_H fun x : F.Site a => a ^ 3 * (F.O3 a x * H (stereo (bx_torY a x)))) (y := y) (c := a ^ 3 * (C * a ^ 2 * (8 * F.Om a y) ^ 3)) (by positivity) fun z hz => by
        have e : smc_H (fun x : F.Site a => a ^ 3 * (F.O3 a x * H (stereo (bx_torY a x)))) z = a ^ 3 * smc_H (smc_ut 3 H a) z := by
          unfold smc_H; rw [mul_add, mul_sum]
          congr 1
          · rw [eu]; ring
          · exact sum_congr rfl fun i _ => by rw [eu, eu, eu]; ring
        have hz1 : F.dst a y z ≤ 1 := hz.trans Y.ls'
        have r : F.nr a z ≤ F.nr a y + 1 := (smc_r_tri a0 y z).trans (add_le_add_right hz1 _)
        have h1 := ((u z).2 (by rw [← es]; change 8 * F.nr a z ≤ _; linarith)).2
        rw [e, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        have := smc_O_near a0 hz1
        have oz := (smc_O_pos (a := a) z).le
        change _ * F.Om a z ^ 3 ≤ _
        change 0 ≤ F.Om a z at oz
        gcongr
      refine h.trans ?_
      calc _ = a ^ 3 * (1000 * K0 * (C * 512) * ((a * smb_s F a) ^ 2 * F.O3 a y)) := by unfold sm_Fam.O3; ring
        _ ≤ _ := by gcongr; linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The spins against the coarse field.** -/
theorem smc_ZVf (F : sm_Fam) (K0 : ℝ) (k : ℕ) : ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ {a t : ℝ} {Pl : ℕ}, smc_Yy F K0 k Pl a t → ∀ c, 0 ≤ c → ∀ g, smc_slo F a c g →
    smc_JV F a t (fun u => F.kf a (fun x => a ^ 3 * g x) u - a ^ 3 * g u) (fun x => a ^ 3 * g x) ≤ c ^ 2 * (Cz / smb_y a ^ 102) := by
  set Cη := |K0| ^ 2 * 40000 + 2048 * |K0| with hη
  set Cn := (81 * k ^ 5 * 2049 ^ 3 * 8 * 40000 : ℝ) with hCn
  refine ⟨1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * Cη) ^ 2 * |K0| + Cn * |K0| ^ 2, by positivity, ?_⟩
  intro a t Pl Y c c0 g hg
  have a0 := Y.a0; have y1 := Y.y1; have K1 := Y.K1; have s1 := Y.s1; have S0 := Y.S0
  have y0 : 0 < smb_y a := by linarith
  have K00 : 0 ≤ K0 := by linarith
  rw [abs_of_nonneg K00] at hη ⊢
  have η0 : 0 ≤ Cη := by positivity
  have as0 : 0 ≤ a * smb_s F a := by positivity
  have as2 : (a * smb_s F a) ^ 2 ≤ K0 ^ 2 / smb_y a ^ 102 := by
    calc _ ≤ (K0 / smb_y a ^ 51) ^ 2 := by gcongr; exact Y.ls
      _ = _ := by rw [div_pow, ← pow_mul]
  have sd16 : 256 ≤ F.side a := by
    have l1 := Y.Z.l1
    calc (256 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ bx_LL a ^ 2 := by gcongr
      _ ≤ bx_LL a ^ (F.pw + 3) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := Y.sd
  set δ := (a * smb_s F a) ^ 2 with hδ
  have δ0 : 0 ≤ δ := by positivity
  obtain ⟨f, hf⟩ : ∃ f : F.Site a → ℝ, ∀ u, f u = (F.kf a (fun x => a ^ 3 * g x) u - a ^ 3 * g u) / a ^ 3 := ⟨_, fun _ => rfl⟩
  have ef : (fun u => F.kf a (fun x => a ^ 3 * g x) u - a ^ 3 * g u) = fun u => a ^ 3 * f u := by funext u; rw [hf]; field_simp
  have o := fun x : F.Site a => smb_O3_pos x
  have fb : ∀ y, |f y| ≤ δ * F.O3 a y * c + c * (if F.side a / 16 < F.nr a y then F.O3 a y else 0) := fun y => by
    rw [hf, abs_div, abs_of_pos (by positivity : 0 < a ^ 3), div_le_iff₀ (by positivity)]
    exact (hg.2 y).trans (le_of_eq (by ring))
  have hG := smc_GGw (t := t) Y.B Y.A.O Y.A.a1 Y.A.sd (f := f) (w := fun y => δ * F.O3 a y * c + c * (if F.side a / 16 < F.nr a y then F.O3 a y else 0)) (w' := fun y => c * (δ * F.O3 a y + (if F.side a / 32 < F.nr a y then F.O3 a y else 0))) (c := 2049 ^ 3) (by positivity)
    (fun x => by have := o x; split_ifs <;> positivity) fb fun r y z hr hz => by
      have oy := o y; have oz := o z
      have h1 : F.O3 a y ≤ 2049 ^ 3 * F.O3 a z := by
        have := pow_le_pow_left₀ (smb_Om_pos y).le (smb_Om_slow a0 (by linarith) hz) 3
        rwa [mul_pow] at this
      have h2 := smb_nr_cu a0 (smb_cu_symm.1 hz)
      have h3 : (if F.side a / 16 < F.nr a y then F.O3 a y else 0) ≤ 2049 ^ 3 * (if F.side a / 32 < F.nr a z then F.O3 a z else 0) := by
        split_ifs with q1 q2
        · exact h1
        · exfalso; apply q2; linarith
        · positivity
        · simp
      calc _ ≤ δ * (2049 ^ 3 * F.O3 a z) * c + c * (2049 ^ 3 * (if F.side a / 32 < F.nr a z then F.O3 a z else 0)) := by gcongr
        _ = _ := by ring
  have ms : a ^ 4 * ∑ x : F.Site a, c * (δ * F.O3 a x + (if F.side a / 32 < F.nr a x then F.O3 a x else 0)) ≤ c * (Cη / smb_y a ^ 102) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    calc _ = c * (δ * (a ^ 4 * ∑ x : F.Site a, F.O3 a x) + (a ^ 4 * ∑ x : F.Site a, (if F.side a / 32 < F.nr a x then F.O3 a x else 0))) := by ring
      _ ≤ c * (K0 ^ 2 / smb_y a ^ 102 * 40000 + (2048 * K0 / smb_y a ^ 102)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul as2 Y.O34 (mul_nonneg (by positivity) (sum_nonneg fun x _ => (o x).le)) (by positivity)) Y.farO) c0
      _ = _ := by rw [hη]; ring
  have m0 : 0 ≤ a ^ 4 * ∑ x : F.Site a, c * (δ * F.O3 a x + (if F.side a / 32 < F.nr a x then F.O3 a x else 0)) := mul_nonneg (by positivity) (sum_nonneg fun x _ => by have := o x; split_ifs <;> positivity)
  rw [ef, smc_GG_JV a0]
  have n1 := (smc_nsc Y.A Y.krs (h := fun x => a ^ 3 * g x) c0 fun y => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < a ^ 3)]
    exact (mul_le_mul_of_nonneg_left (hg.1 y) (by positivity)).trans (le_of_eq (by unfold smb_hX; ring))).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left as2 (by positivity)) (by positivity))
  have g1 : F.GG a t f f ≤ c ^ 2 * (1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * Cη) ^ 2 * K0 / smb_y a ^ 102) := by
    calc _ ≤ 1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * (c * (Cη / smb_y a ^ 102))) ^ 2 * (K0 * smb_y a ^ 100) := by
          refine hG.trans ?_
          have : F.S a t ≤ K0 * smb_y a ^ 100 := by linarith [Y.S1]
          gcongr
      _ = c ^ 2 * (1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * Cη) ^ 2 * K0) * (smb_y a ^ 100 / smb_y a ^ 204) := by rw [show 204 = 102 * 2 by norm_num, pow_mul]; ring
      _ ≤ c ^ 2 * (1024 * (2049 / 2) ^ 6 * (2049 ^ 3 * Cη) ^ 2 * K0) * (1 / smb_y a ^ 102) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]; exact pow_le_pow_right₀ y1 (by norm_num)
      _ = _ := by ring
  refine (add_le_add g1 n1).trans (le_of_eq ?_)
  rw [hCn]; ring
end Rg
