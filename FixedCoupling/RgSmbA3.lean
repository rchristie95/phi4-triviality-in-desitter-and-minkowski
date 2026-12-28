import FixedCoupling.RgBxS10
import FixedCoupling.RgCrX4
/-!
# P4, part 3: the two-point function of the torus near the origin, for `t = 0`

`smb_far0`: the faces. `smb_ir0`: the cube is cut out of the torus; inside it the critical infrared bound holds, and the faces are exponentially far from the origin.
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
set_option linter.unusedVariables false
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm mx nrm_le le_nrm)

/-- As `bxS_at` (`RgBxS11`, which cannot be imported together with `RgCrDef`). -/
theorem smb_at {T : bx_Fam} {q : ℕ} (G : bx_Geo T q) (Cz : ℝ) : ∀ᶠ a in 𝓝[>] 0, ∀ t, 0 ≤ t → t ≤ Cz * T.zs a → bxS_At T q a t (bx_LL a) := by
  obtain ⟨Cs, hs⟩ := G.side
  obtain ⟨c, C, c0, hz⟩ := G.zs
  obtain ⟨c', C', c0', hw⟩ := G.w
  have small : ∀ᶠ a : ℝ in 𝓝[>] 0, a ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a h using h.2
  have thr : ∀ᶠ x : ℝ in atTop, 2 / (c' * c) ≤ x ^ (1 / 3 : ℝ) := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop _
  filter_upwards [hs, hz, G.u, hw, small, self_mem_nhdsWithin, bxS_LL.eventually (bxS_third (|Cz| * |C|)), bxS_LL.eventually (bxS_third (|C'| * |C|)), bxS_LL.eventually thr,
    bxS_LL.eventually (eventually_ge_atTop (2048 ^ 2)), bxS_LL.eventually (bxS_exp 2)] with a h1 h2 h3 h4 a1 a0 k1 k2 k3 k4 k5 t t0 ht
  have a0 : 0 < a := a0
  have x0 : 0 < bx_LL a := by linarith
  have r0 : 0 ≤ bx_LL a ^ (1 / 3 : ℝ) := by positivity
  have z0 : 0 ≤ T.zs a := le_trans (by positivity) h2.1
  have zC : T.zs a ≤ |C| * bx_LL a ^ (1 / 3 : ℝ) := h2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) r0)
  have zz : ∀ D : ℝ, D * T.zs a ≤ |D| * |C| * bx_LL a ^ (1 / 3 : ℝ) := fun D => by
    calc D * T.zs a ≤ |D| * T.zs a := mul_le_mul_of_nonneg_right (le_abs_self D) z0
      _ ≤ |D| * (|C| * bx_LL a ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left zC (abs_nonneg _)
      _ = _ := by ring
  refine ⟨a0, a1, t0, ht.trans ((zz Cz).trans k1), rfl, k4, ?_, h1.1, h3, fun z => (h4 z).1, fun z => ?_, fun z => (h4 z).2.2.1, fun z hz => ?_⟩
  · rw [← bxS_LLe a0] at k5; exact k5
  · refine (h4 z).2.1.trans ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((zz C').trans k2) (by positivity)
  · refine le_trans ?_ ((h4 z).2.2.2 hz)
    rw [← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)] at k3
    calc (2 : ℝ) ≤ c' * (c * bx_LL a ^ (1 / 3 : ℝ)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2.1 c0'.le

lemma smb_two {x : ℝ} {m : ℕ} (x0 : 0 ≤ x) (hm : 16 * x ≤ m) : 1 / (2 : ℝ) ^ m ≤ Real.exp (-x) ^ 11 := by
  have h : Real.exp (11 * x) ≤ 2 ^ m := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_gt_d9
    nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ Real.log 2)]
  rw [← Real.exp_natCast_mul]
  calc 1 / (2 : ℝ) ^ m ≤ 1 / Real.exp (11 * x) := one_div_le_one_div_of_le (Real.exp_pos _) h
    _ = _ := by rw [one_div, ← Real.exp_neg]; congr 1; push_cast; ring

lemma smb_steps (q : ℕ) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ x : ℝ in atTop, ∀ (a : ℝ) (n r : ℕ), a = Real.exp (-x) → x ^ (q + 3) ≤ a * n → (r : ℝ) ^ 2 ≤ C / (a ^ 2 / x ^ (2 * q)) * ((2 * q + 3) * x) ^ 2 →
    ⌈16 * x⌉₊ * (r + 1) ≤ n / 32 := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (32 * 17 * (√C * (2 * q + 3) + 1))] with x x1 k a n r ha hn hr
  have x0 : 0 < x := by linarith
  have a0 : 0 < a := by rw [ha]; exact Real.exp_pos _
  have a1 : a ≤ 1 := by rw [ha]; exact Real.exp_le_one_iff.2 (by linarith)
  have r1 : a * r ≤ √C * (2 * q + 3) * x ^ (q + 1) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt C0]
    refine (mul_le_mul_of_nonneg_left hr (sq_nonneg a)).trans (le_of_eq ?_)
    field_simp
    ring
  have m1 : (⌈16 * x⌉₊ : ℝ) ≤ 17 * x := by have := (Nat.ceil_lt_add_one (show 0 ≤ 16 * x by positivity)).le; linarith
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have key : (⌈16 * x⌉₊ : ℝ) * (r + 1) * 32 * a ≤ n * a := by
    have one : (1 : ℝ) ≤ x ^ (q + 1) := one_le_pow₀ x1
    calc _ = (⌈16 * x⌉₊ : ℝ) * (a * r + a) * 32 := by ring
      _ ≤ (17 * x) * (√C * (2 * q + 3) * x ^ (q + 1) + x ^ (q + 1)) * 32 := by gcongr; linarith
      _ = 32 * 17 * (√C * (2 * q + 3) + 1) * x ^ (q + 2) := by ring
      _ ≤ x ^ (q + 3) := bxS_pw x1 k le_rfl
      _ ≤ _ := by linarith
  exact_mod_cast le_of_mul_le_mul_right key a0

section
variable {l b a : ℝ} {n : ℕ} [NeZero n] {bT : Tor n → ℝ} {β : Z4 → ℝ}

lemma smb_far (x y : Tor n) (nz : (bx_tK n - bxS_tC n) x y ≠ 0) : n ≤ 2 * nrm (bxS_c x) + 2 ∧ n ≤ 2 * nrm (bxS_c y) + 2 := by
  have h1 : ∀ x y : Tor n, (bx_tK n - bxS_tC n) x y ≠ 0 → n ≤ 2 * nrm (bxS_c x) + 2 := fun x y nz => by
    by_contra k
    push Not at k
    refine nz ?_
    rw [Matrix.sub_apply, sub_eq_zero]
    unfold bxS_tC
    rw [Matrix.of_apply, bxS_tK_sum, bxS_fl_sum]
    refine Finset.sum_congr rfl fun q _ => if_congr ?_ rfl rfl
    constructor
    · intro h
      have : 2 * nrm (bxS_c x + bxS_st q) < n := by have := (bxS_nrm_st (y := bxS_c x) q).1; omega
      rw [h, ← bxS_c_pr this, bxS_pr_add, bxS_pr_c]
    · intro h
      have := congrArg (pr n) h
      rwa [bxS_pr_add, bxS_pr_c, bxS_pr_c] at this
  refine ⟨h1 x y nz, h1 y x ?_⟩
  rw [Matrix.sub_apply] at nz ⊢
  rwa [bx_tK_symm.apply, bxS_tC_symm.apply]

/-- Inside the cut cube, for `t = 0`: at most the critical two-point function of the box. -/
lemma smb_cube {V : Finset Z4} (H : bxS_Set l b a 0 n V bT β) (x y : Tor n) : S2 (fun _ => l) bT (bxS_tC n) x y ≤ bx_G l b a 0 V (bxS_c x) (bxS_c y) := by
  have hl : ∀ _ : V, 0 < l := fun _ => H.l0
  have h := bxS_avD H fun φ => φ x * φ y
  unfold S2
  rw [← h]
  change S2 (fun _ => l) (fun x : V => bxS_bM b a 0 β x) (bxS_KD n V) (bxS_e H.emb x) (bxS_e H.emb y) ≤ _
  refine (S2_mono hl bxS_KD_nn bxS_KD_le _ _).trans ?_
  refine (bxS_S2_anti (b := fun _ : V => 2 * b) hl bxS_nK_nn (fun z => by unfold bxS_bM; have := H.β0 z; linarith) _ _).trans (le_of_eq ?_)
  unfold bx_G
  rw [dite_eq_left ⟨H.emb x, H.emb y⟩]
  have : bx_KL a 0 V = bxS_nK V := by
    rw [bxS_KL]; ext u v; simp [Matrix.add_apply, Matrix.diagonal_apply]
  rw [this]; rfl

lemma smb_gr_mx (x y : Z4) : bx_gr x y ≤ 1 / (mx (x - y) : ℝ) ^ 2 := by
  unfold bx_gr
  have nn : 0 ≤ ∑ i, ((x i : ℝ) - y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have m0 : (0 : ℝ) < mx (x - y) := by have := mx1 (x - y); linarith
  refine one_div_le_one_div_of_le (by positivity) ?_
  unfold mx
  rcases le_total 1 (nrm (x - y)) with h | h
  · rw [max_eq_right h]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty fun i => ((x - y) i).natAbs
    have hi' : nrm (x - y) = ((x - y) i).natAbs := hi
    have := Finset.single_le_sum (f := fun i => ((x i : ℝ) - y i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have e : ((nrm (x - y) : ℕ) : ℝ) ^ 2 = ((x i : ℝ) - y i) ^ 2 := by
      rw [hi', Nat.cast_natAbs, Int.cast_abs, sq_abs]; simp
    rw [e]; linarith
  · rw [max_eq_left h]; push_cast; linarith
end
end Rg
