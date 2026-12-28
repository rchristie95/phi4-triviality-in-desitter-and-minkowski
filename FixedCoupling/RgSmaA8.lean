import FixedCoupling.RgSmDef2
import FixedCoupling.RgSmaA5
import FixedCoupling.RgSmaA7

/-!
# Package P1, part 8: the matrices of `sm_Fam` and the fields `pd`, `kb`, `kd`, `c1` of `sm_Dict`
-/
open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
namespace Rg
variable {F : sm_Fam}

lemma sma_k : 0 < sh_k ∧ sh_k < 1 / 2 := by unfold sh_k sh_e; norm_num

/-- What the matrices need of one spacing. -/
structure sma_Ok (F : sm_Fam) (a : ℝ) : Prop where
  j : 1 ≤ F.J a
  n : F.J a + F.m a + 2 ≤ F.N a

lemma sma_ok (B : sm_Base F) : ∀ᶠ a in 𝓝[>] 0, sma_Ok F a := by
  filter_upwards [B.J, B.mm sh_k sma_k.1 sma_k.2] with a h1 h2
  exact ⟨h1.1, h2.1⟩

section
variable (B : sm_Base F) {a : ℝ} (h : sma_Ok F a)
include B
lemma sma_L1 : (1 : ℝ) ≤ F.L := by have := B.L1; exact_mod_cast (by omega : 1 ≤ F.L)
lemma sma_Nc : 2 ≤ F.Nc := by have := B.Nc; omega
lemma sma_m0 (a : ℝ) : 0 < F.m2 a := by have := sma_L1 B; unfold sm_Fam.m2; positivity
lemma sma_m1 (a : ℝ) : F.m2 a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (sma_L1 B))
lemma sma_mM (a : ℝ) : F.m2 a * ((F.L ^ F.N a : ℕ) : ℝ) ^ 2 = 1 := by
  have := sma_L1 B
  unfold sm_Fam.m2; push_cast; rw [← pow_mul, mul_comm (F.N a) 2]; exact inv_mul_cancel₀ (by positivity)

lemma sma_S (a : ℝ) : 1 ≤ (F.L : ℝ) ^ (F.J a + F.m a) := one_le_pow₀ (sma_L1 B)
include h
lemma sma_SM : (F.L : ℝ) ^ (F.J a + F.m a) ≤ ((F.L ^ F.N a : ℕ) : ℝ) := by
  push_cast; exact pow_le_pow_right₀ (sma_L1 B) (by have := h.n; omega)

lemma sma_mS : F.m2 a * ((F.L : ℝ) ^ (F.J a + F.m a)) ^ 2 ≤ 1 := by
  rw [← sma_mM B a]
  have := sma_S B a
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (sma_SM B h) 2) (sma_m0 B a).le

lemma sma_wW : (F.par a).w (F.J a + F.m a) = sma_W F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2) := by
  refine (st_wj_eq (sma_Nc B) F.L (F.N a) (F.J a + F.m a) zero_le_one 0 (F.m2 a)).trans ?_
  rw [cov_Tj, if_neg (by have := h.j; omega), one_mul]; rfl

lemma sma_T0 : (0:ℝ) ≤ (F.L : ℝ) ^ (F.J a + F.m a) / 2 := by have := sma_S B a; positivity

lemma sma_C1eq : F.C1 a = sma_C1 F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2) := by
  unfold sm_Fam.C1
  rw [sma_wW B h]
  exact sub_eq_of_eq_add (sma_add (sma_Nc B) (sma_m0 B a) (sma_m1 B a) (sma_T0 B h))

lemma sma_pd : (F.C1 a).PosDef ∧ (F.DD a).PosSemidef := by
  have p : (F.C1 a).PosDef := by
    rw [sma_C1eq B h]; exact sma_C1_pos (sma_Nc B) (sma_m0 B a) (sma_m1 B a) (sma_T0 B h)
  refine ⟨p, sma_schur (sma_C (sma_m0 B a)).1 p.posSemidef (sma_W_psd (T := (F.L : ℝ) ^ (F.J a + F.m a) / 2) (sma_Nc B) (sma_m0 B a) (sma_m1 B a)) ?_⟩
  rw [sma_C1eq B h]
  exact sma_add (sma_Nc B) (sma_m0 B a) (sma_m1 B a) (sma_T0 B h)

lemma sma_kkeq : F.kk a = fun x y => sma_kg (F.m2 a) (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) (y - x) := by
  unfold sm_Fam.kk
  rw [sma_C1eq B h]
  exact funext fun x => funext fun y => sma_kk_eq (sma_m0 B a) x y

lemma sma_DDeq : F.DD a = fun x y => sma_dg (F.m2 a) (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) (y - x) := by
  unfold sm_Fam.DD
  rw [sma_C1eq B h]
  exact funext fun x => funext fun y => sma_DD_eq (sma_m0 B a) x y
end

/-- `|∇ⁿC₁(z)| ≤ C max(S,|z|)^{-2-n}` for the kernel. -/
lemma sma_gb (B : sm_Base F) : ∃ C, 0 ≤ C ∧ ∀ a, sma_Ok F a → ∀ as : List (Fin 4 → ℤ), (∀ b ∈ as, cov_IsStep b) → as.length ≤ 8 * F.q.P + 16 → ∀ z : F.Site a,
    |cov_diffs (as.map (mom_pr (F.L ^ F.N a))) (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) z| ≤ C / max ((F.L : ℝ) ^ (F.J a + F.m a)) (cov_len z : ℝ) ^ (as.length + 2) := by
  have hNc := B.Nc
  obtain ⟨C, C0, H⟩ := sma_G_dec (cov_cut_f0 (sma_Nc B)) (by omega) (cov_f0_zero F.Nc) (K := 8 * F.q.P + 16) (by omega)
  refine ⟨C * 2 ^ (8 * F.q.P + 18), by positivity, fun a h as has hl z => ?_⟩
  have S1 := sma_S B a
  set S := (F.L : ℝ) ^ (F.J a + F.m a)
  have hS := sma_SM B h
  refine (H _ (F.m2 a) (S / 2) (sma_m0 B a) (sma_m1 B a) (by linarith) (by linarith) (sma_mM B a) as has hl z).trans ?_
  set l : ℝ := (cov_len z : ℝ)
  have l0 : 0 ≤ l := Nat.cast_nonneg _
  have m0 : 0 < max S l := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h1 : max S l / 2 ≤ max (S / 2) l := by
    rcases le_total S l with q | q
    · rw [max_eq_right q]; exact le_trans (by linarith) (le_max_right _ _)
    · rw [max_eq_left q]; exact le_max_left _ _
  calc C * (max (S / 2) l ^ (as.length + 2))⁻¹ ≤ C * ((max S l / 2) ^ (as.length + 2))⁻¹ := by gcongr
    _ = C * 2 ^ (as.length + 2) / max S l ^ (as.length + 2) := by rw [div_pow, inv_div]; ring
    _ ≤ C * 2 ^ (8 * F.q.P + 18) / max S l ^ (as.length + 2) := by
        have : (2:ℝ) ^ (as.length + 2) ≤ 2 ^ (8 * F.q.P + 18) := pow_le_pow_right₀ one_le_two (by omega)
        gcongr

/-- **The kernels.** -/
theorem sma_ker (B : sm_Base F) : (∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, let S := (F.L : ℝ) ^ (F.J a + F.m a); ∀ n ≤ 4 * F.q.P + 6, ∀ n' ≤ 4 * F.q.P + 6, ∀ (w : Fin n → Fin 4 × Bool) (w' : Fin n' → Fin 4 × Bool) (x y : F.Site a),
      |norm_diffs w (fun z => F.kk a z y) x| ≤ C / S ^ (4 + n) ∧ |norm_diffs w (fun z => norm_diffs w' (F.DD a z) y) x| ≤ C / S ^ (2 + n + n')) ∧
    (∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, let S := (F.L : ℝ) ^ (F.J a + F.m a); ∀ x y,
      |F.kk a x y| ≤ C / S ^ 4 ∧ (F.kk a x y ≠ 0 → (cov_len (y - x) : ℝ) ≤ C * S) ∧ |F.DD a x y| ≤ C / S ^ 2 ∧ (F.DD a x y ≠ 0 → (cov_len (y - x) : ℝ) ≤ C * S)) := by
  obtain ⟨C, C0, H⟩ := sma_gb B
  obtain ⟨C', C0', H'⟩ := sma_kernels (8 * F.q.P + 14) 2 C0
  have key : ∀ a, sma_Ok F a → _ := fun a h => H' (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a)) (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) (sma_S B a) (sma_m0 B a).le (sma_mS B h)
    (fun as has hl z => (H a h as has (by omega) z).trans (by have := sma_S B a; gcongr; exact le_max_left _ _))
    (fun z hz => (sma_kg_rng (sma_Nc B) (sma_m0 B a) (sma_m1 B a) (sma_T0 B h) hz).trans (by have := sma_S B a; push_cast; linarith))
  have kd : ∀ᶠ a in 𝓝[>] 0, let S := (F.L : ℝ) ^ (F.J a + F.m a); ∀ n ≤ 4 * F.q.P + 6, ∀ n' ≤ 4 * F.q.P + 6, ∀ (w : Fin n → Fin 4 × Bool) (w' : Fin n' → Fin 4 × Bool) (x y : F.Site a),
      |norm_diffs w (fun z => F.kk a z y) x| ≤ C' / S ^ (4 + n) ∧ |norm_diffs w (fun z => norm_diffs w' (F.DD a z) y) x| ≤ C' / S ^ (2 + n + n') := by
    filter_upwards [sma_ok B] with a h
    intro S n hn n' hn' w w' x y
    have K := key a h
    constructor
    · have e : norm_diffs w (fun z => F.kk a z y) x = mom_DD (F.kk a) (List.ofFn w) [] x y := rfl
      have := (K (mom_steps (List.ofFn w) []) (mom_steps_ok _ _) (by simp [mom_steps_length]; omega) (y - x)).1
      rw [e, sma_kkeq B h, mom_DD_ker]
      simpa [mom_steps_length] using this
    · have e : norm_diffs w (fun z => norm_diffs w' (F.DD a z) y) x = mom_DD (F.DD a) (List.ofFn w) (List.ofFn w') x y := rfl
      have := (K (mom_steps (List.ofFn w) (List.ofFn w')) (mom_steps_ok _ _) (by simp [mom_steps_length]; omega) (y - x)).2
      rw [e, sma_DDeq B h, mom_DD_ker]
      simpa [mom_steps_length, add_assoc] using this
  refine ⟨⟨C', kd⟩, max C' 2, ?_⟩
  filter_upwards [sma_ok B] with a h
  intro S x y
  have S1 : 1 ≤ S := sma_S B a
  have K := key a h [] (by simp) (Nat.zero_le _) (y - x)
  have T0 := sma_T0 B h
  have hS : S = (F.L : ℝ) ^ (F.J a + F.m a) := rfl
  have R : 2 * S ≤ max C' 2 * S := by gcongr; exact le_max_right _ _
  rw [sma_kkeq B h, sma_DDeq B h]
  refine ⟨?_, fun hz => ?_, ?_, fun hz => ?_⟩
  · refine (show _ ≤ C' / S ^ 4 from K.1).trans ?_
    gcongr; exact le_max_left _ _
  · have := sma_kg_rng (sma_Nc B) (sma_m0 B a) (sma_m1 B a) T0 hz
    rw [← hS] at this; linarith
  · refine (show _ ≤ C' / S ^ 2 from K.2).trans ?_
    gcongr; exact le_max_left _ _
  · have := sma_dg_rng (sma_Nc B) (sma_m0 B a) (sma_m1 B a) T0 hz
    rw [← hS] at this; linarith

theorem sma_c1 (B : sm_Base F) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] 0, let S := (F.L : ℝ) ^ (F.J a + F.m a); (∀ x y z, F.C1 a (x + z) (y + z) = F.C1 a x y) ∧ (F.C1 a).IsSymm ∧
    ∀ n ≤ 8 * F.q.P + 16, ∀ (w : Fin n → Fin 4 × Bool) (x : F.Site a), |norm_diffs w (F.C1 a 0) x| ≤ C / max S (cov_len x : ℝ) ^ (2 + n) := by
  obtain ⟨C, C0, H⟩ := sma_gb B
  refine ⟨C, ?_⟩
  filter_upwards [sma_ok B] with a h
  intro S
  refine ⟨fun x y z => ?_, ?_, fun n hn w x => ?_⟩
  · rw [sma_C1eq B h]; simp only [sma_C1, Matrix.of_apply, add_sub_add_right_eq_sub]
  · have := (sma_pd B h).1.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  · have e : norm_diffs w (F.C1 a 0) x = mom_DD (F.C1 a) [] (List.ofFn w) 0 x := rfl
    have := H a h (mom_steps [] (List.ofFn w)) (mom_steps_ok _ _) (by simp [mom_steps_length]; omega) (x - 0)
    rw [e, sma_C1eq B h]
    refine (congrArg abs (mom_DD_ker (sma_g F.Nc (F.L ^ F.N a) (F.m2 a) ((F.L : ℝ) ^ (F.J a + F.m a) / 2)) [] (List.ofFn w) 0 x)).le.trans ?_
    rw [mom_steps_length, List.length_nil, List.length_ofFn, zero_add, add_comm n 2, sub_zero] at this
    rw [sub_zero]
    exact this
end Rg
