import FixedCoupling.RgBxS8
import FixedCoupling.RgBxS9
import FixedCoupling.RgBxDef
import FixedCoupling.RgCrX9
import DSTriviality.BridgeMass
/-!
# Package B-b, part 10: the data of a torus family satisfy `bxS_Dat`
-/
open MeasureTheory Filter Topology FlatTriviality
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb nrm)

lemma bxS_LL : Tendsto bx_LL (𝓝[>] 0) atTop := by
  have : bx_LL = fun a : ℝ => Real.log a⁻¹ := by ext a; unfold bx_LL; rw [one_div]
  rw [this]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

lemma bxS_LLe {a : ℝ} (a0 : 0 < a) : a = Real.exp (-bx_LL a) := by
  unfold bx_LL
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log a0]

lemma bxS_third (D : ℝ) : ∀ᶠ x : ℝ in atTop, D * x ^ (1 / 3 : ℝ) ≤ x := by
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).eventually_ge_atTop D, eventually_gt_atTop 0] with x h x0
  calc _ ≤ x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = x := by rw [← Real.rpow_add x0]; norm_num

section
variable {n : ℕ} [NeZero n] {a : ℝ}
/-- The lengths. -/
lemma bxS_nr_ge (a0 : 0 < a) (z : Tor n) : a * nrm (bxS_c z) ≤ bx_nr (bx_torY a z) := by
  unfold bx_nr
  refine Real.le_sqrt_of_sq_le ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty fun i => (bxS_c z i).natAbs
  have hi' : nrm (bxS_c z) = (bxS_c z i).natAbs := hi
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => bx_torY a z i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  rw [hi']
  unfold bx_torY bxS_c
  rw [mul_pow, mul_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]

lemma bxS_nr_le (a0 : 0 < a) (z : Tor n) : bx_nr (bx_torY a z) ≤ 2 * (a * nrm (bxS_c z)) := by
  unfold bx_nr
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ i, bx_torY a z i ^ 2 ≤ (a * nrm (bxS_c z)) ^ 2 := fun i => by
    unfold bx_torY
    have := Current.le_nrm (bxS_c z) i
    have h2 : ((bxS_c z i).natAbs : ℝ) ≤ nrm (bxS_c z) := by exact_mod_cast this
    rw [mul_pow, mul_pow, ← sq_abs ((z i).valMinAbs : ℝ)]
    have h3 : |((z i).valMinAbs : ℝ)| = ((bxS_c z i).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]; rfl
    rw [h3]; gcongr
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

lemma bxS_conf (a : ℝ) (z : Tor n) : conf (bx_torY a z) = cf a (bxS_c z) := rfl
end

open Classical in
/-- The added mass on `ℤ⁴`: on the cube of the torus the difference of the site masses, outside it a constant up to `2 n`. -/
noncomputable def bxS_β (T : bx_Fam) (q : ℕ) (a t : ℝ) (x : Z4) : ℝ :=
  if ∃ z : Tor (T.n a), bxS_c z = x then a ^ 2 * T.w a (pr (T.n a) x) + t * a ^ 2 * cf a x ^ 2 * (1 - T.u a (pr (T.n a) x))
  else if nrm x ≤ 2 * T.n a then 2 * a ^ 2 / bx_LL a ^ (2 * q) else 0

/-- What is used of the family at one spacing. `x = 𝖫`, `P = a n`. -/
structure bxS_At (T : bx_Fam) (q : ℕ) (a t x : ℝ) : Prop where
  a0 : 0 < a
  a1 : a ≤ 1
  t0 : 0 ≤ t
  tx : t ≤ x
  ex : bx_LL a = x
  x1 : 2048 ^ 2 ≤ x
  xa : x ^ 2 * a ≤ 1
  side : x ^ (q + 3) ≤ a * T.n a
  u : ∀ z, 0 ≤ T.u a z ∧ T.u a z ≤ 1 ∧ (bx_nr (bx_torY a z) ≤ a * T.n a / 4 → T.u a z = 1)
  w0 : ∀ z, 0 ≤ T.w a z
  wu : ∀ z, T.w a z ≤ x / x ^ (2 * q)
  wn : ∀ z, bx_nr (bx_torY a z) ≤ x ^ q → T.w a z = 0
  wl : ∀ z, 3 / 2 * x ^ q ≤ bx_nr (bx_torY a z) → 2 / x ^ (2 * q) ≤ T.w a z

section
variable {T : bx_Fam} {q : ℕ} {a t x : ℝ}

lemma bxS_β_in (z : Tor (T.n a)) : bxS_β T q a t (bxS_c z) = a ^ 2 * T.w a z + t * a ^ 2 * cf a (bxS_c z) ^ 2 * (1 - T.u a z) := by
  unfold bxS_β; rw [ite_eq_left ⟨z, rfl⟩, bxS_pr_c]

/-- The lump is small at `|y| ≥ P/32`. -/
lemma bxS_lump (H : bxS_At T q a t x) {y : ℝ} (hy : a * T.n a / 32 ≤ y) {v : ℝ} (v0 : 0 ≤ v) (hv : v ≤ 2 / y ^ 2) : t * v ^ 2 ≤ 1 / x ^ (2 * q) := by
  have x0 : 0 < x := by linarith [H.x1]
  have x1 : 1 ≤ x := by linarith [H.x1]
  have s := H.side
  have y0 : 0 < y := lt_of_lt_of_le (by have : 0 < x ^ (q + 3) := by positivity
                                        linarith) hy
  have h1 : v ≤ 2048 / x ^ (2 * q + 6) := by
    refine hv.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : x ^ (q + 3) ≤ 32 * y := by linarith
    have := pow_le_pow_left₀ (by positivity) this 2
    calc 2 * x ^ (2 * q + 6) = 2 * (x ^ (q + 3)) ^ 2 := by ring
      _ ≤ _ := by nlinarith
  calc t * v ^ 2 ≤ x * (2048 / x ^ (2 * q + 6)) ^ 2 := mul_le_mul H.tx (pow_le_pow_left₀ v0 h1 2) (sq_nonneg _) x0.le
    _ = 2048 ^ 2 * x ^ 1 / x ^ (4 * q + 12) := by rw [div_pow]; ring
    _ ≤ 1 / x ^ (2 * q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc _ = 2048 ^ 2 * x ^ (2 * q + 1) := by ring
          _ ≤ _ := bxS_pw x1 H.x1 (by omega)

lemma bxS_set (H : bxS_At T q a t x) {l b : ℝ} (hl : 0 < l) (hb : Critical (phiSpin (l / 4) b) 1) {N : ℕ} (hN : T.n a ≤ N) :
    bxS_Set l b a t (T.n a) (zb N) (fun z => T.mass (2 * b - 8) a t z + 8) (bxS_β T q a t) := by
  refine ⟨hl, hb, H.a0, H.a1, H.t0, fun z => mem_zb.2 (by have := bxS_c_le z; omega), fun y => ?_, fun z => ?_⟩
  · have := H.a0; have := H.t0
    unfold bxS_β
    split_ifs
    · have := H.w0 (pr (T.n a) y); have := (H.u (pr (T.n a) y)).2.1
      have : 0 ≤ 1 - T.u a (pr (T.n a) y) := by linarith
      positivity
    · rw [H.ex]; have := H.x1; have : 0 < x := by linarith
      positivity
    · exact le_rfl
  · rw [bxS_β_in]
    unfold bx_Fam.mass
    rw [bxS_conf]; ring

theorem bxS_dat (H : bxS_At T q a t x) {l b : ℝ} {m r : ℕ} {S W : Finset Z4} (S0 : (0 : Z4) ∈ S) (Sr : S ⊆ zb r) (SW : ∀ x ∈ S, ∀ y, Spin.nn x y → y ∈ W)
    (su : ∑' y, SS (GS.nphi (l / 4) (2 * b + a ^ 2 / x ^ (2 * q))) 1 y ≠ ∞) (fx : Ys (GS.nphi (l / 4) (2 * b + a ^ 2 / x ^ (2 * q))) 1 S W ≤ 1 / 2) (mr : m * (r + 1) ≤ T.n a / 32) :
    bxS_Dat l b a t (T.n a) (bxS_β T q a t) (x ^ q) (2 * x / (x ^ q) ^ 2) (a ^ 2 / x ^ (2 * q)) m r S W := by
  have a0 := H.a0; have a1 := H.a1; have t0 := H.t0
  have x1' := H.x1
  have x0 : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have s := H.side
  have xq : (x ^ q) ^ 2 = x ^ (2 * q) := by ring
  have X3 : 64 * x ^ q ≤ x ^ (q + 3) := bxS_pw x1 (by linarith) (by omega)
  have Xq : 1 ≤ x ^ q := one_le_pow₀ x1
  have n0 : (0 : ℝ) < T.n a := by exact_mod_cast Nat.pos_of_ne_zero (T.n0 a).out
  have P0 : 0 < a * T.n a := by positivity
  have n64 : 64 ≤ T.n a := by
    have : (64 : ℝ) ≤ T.n a := by nlinarith
    exact_mod_cast this
  have nrz : ∀ y : Z4, (¬ ∃ z : Tor (T.n a), bxS_c z = y) → a * T.n a ≤ 2 * (a * nrm y) := fun y hy => by
    have := bxS_out hy
    have : (T.n a : ℝ) ≤ 2 * nrm y := by exact_mod_cast this
    nlinarith
  refine ⟨n64, by positivity, by positivity, fun y => ?_, fun y hy => ?_, fun y h1 h2 => ?_, ?_, S0, Sr, SW, su, fx, mr⟩
  · rw [xq]
    by_cases h : ∃ z : Tor (T.n a), bxS_c z = y
    · obtain ⟨z, rfl⟩ := h
      rw [bxS_β_in]
      have k1 := H.wu z
      obtain ⟨u0, u1, u2⟩ := H.u z
      have k2 : t * cf a (bxS_c z) ^ 2 * (1 - T.u a z) ≤ 1 / x ^ (2 * q) := by
        by_cases k : bx_nr (bx_torY a z) ≤ a * T.n a / 4
        · rw [u2 k, sub_self, mul_zero]; positivity
        · have cp := bx_cf_pos a (bxS_c z)
          have hv : cf a (bxS_c z) ≤ 2 / bx_nr (bx_torY a z) ^ 2 := by
            have nn : 0 < bx_nr (bx_torY a z) := by linarith
            rw [← bxS_conf]
            unfold conf
            have e : bx_nr (bx_torY a z) ^ 2 = ∑ i, bx_torY a z i ^ 2 := by unfold bx_nr; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            rw [e] 
            exact div_le_div_of_nonneg_left (by norm_num) (by rw [← e]; positivity) (by linarith)
          have := bxS_lump H (y := bx_nr (bx_torY a z)) (by linarith) cp.le hv
          have pos : 0 ≤ t * cf a (bxS_c z) ^ 2 := by positivity
          nlinarith
      have k3 : 1 / x ^ (2 * q) ≤ x / x ^ (2 * q) := div_le_div_of_nonneg_right x1 (by positivity)
      have k4 : a ^ 2 * T.w a z + t * a ^ 2 * cf a (bxS_c z) ^ 2 * (1 - T.u a z) = a ^ 2 * (T.w a z + t * cf a (bxS_c z) ^ 2 * (1 - T.u a z)) := by ring
      rw [k4]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
      have : 2 * x / x ^ (2 * q) = x / x ^ (2 * q) + x / x ^ (2 * q) := by ring
      linarith
    · unfold bxS_β
      rw [ite_eq_right h, H.ex]
      split_ifs
      · have k := div_le_div_of_nonneg_right (c := x ^ (2 * q)) (show (2 : ℝ) ≤ 2 * x by linarith) (by positivity)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k (sq_nonneg a))
        ring
      · positivity
  · by_cases h : ∃ z : Tor (T.n a), bxS_c z = y
    · obtain ⟨z, rfl⟩ := h
      refine ⟨?_, by have := bxS_c_le z; omega⟩
      have g := bxS_nr_le a0 z
      by_contra k
      push Not at k
      refine hy ?_
      rw [bxS_β_in, H.wn z (by linarith), (H.u z).2.2 (by linarith)]
      ring
    · have := nrz y h
      refine ⟨by linarith, ?_⟩
      by_contra k
      exact hy (by unfold bxS_β; rw [ite_eq_right h, ite_eq_right k])
  · have g1 : a * T.n a / 32 ≤ a * nrm y := by
      have : (T.n a : ℝ) ≤ 32 * nrm y := by exact_mod_cast (by omega : T.n a ≤ 32 * nrm y)
      nlinarith
    have L := bxS_lump H g1 (bx_cf_pos a y).le (bxS_cf_le a0 (by omega) le_rfl)
    have B : 2 * a ^ 2 / x ^ (2 * q) ≤ bxS_β T q a t y := by
      by_cases h : ∃ z : Tor (T.n a), bxS_c z = y
      · obtain ⟨z, rfl⟩ := h
        rw [bxS_β_in]
        have k1 := H.wl z (by
          have := bxS_nr_ge a0 z
          have X4 : 64 * x ^ q ≤ x ^ (q + 3) := X3
          linarith)
        have k2 := (H.u z).2.1
        have k3 : 0 ≤ t * a ^ 2 * cf a (bxS_c z) ^ 2 * (1 - T.u a z) := mul_nonneg (by positivity) (by linarith)
        have k4 := mul_le_mul_of_nonneg_left k1 (sq_nonneg a)
        calc 2 * a ^ 2 / x ^ (2 * q) = a ^ 2 * (2 / x ^ (2 * q)) := by ring
          _ ≤ _ := by linarith
      · unfold bxS_β; rw [ite_eq_right h, ite_eq_left h2, H.ex]
    unfold bxS_bM
    have L2 := mul_le_mul_of_nonneg_left L (sq_nonneg a)
    have e1 : a ^ 2 * (t * cf a y ^ 2) = t * a ^ 2 * cf a y ^ 2 := by ring
    have e2 : 2 * a ^ 2 / x ^ (2 * q) = 2 * (a ^ 2 * (1 / x ^ (2 * q))) := by ring
    have e3 : a ^ 2 / x ^ (2 * q) = a ^ 2 * (1 / x ^ (2 * q)) := by ring
    rw [e1] at L2; rw [e2] at B; rw [e3]
    linarith
  · have h1 := H.xa
    have h2 := H.tx
    calc 4 * (t * a ^ 2) ≤ x * (x * a ^ 2) := by
          have : 0 ≤ a ^ 2 := sq_nonneg a
          have q1 : t * a ^ 2 ≤ x * a ^ 2 := mul_le_mul_of_nonneg_right h2 this
          have q2 : 0 ≤ x * a ^ 2 := by positivity
          nlinarith
      _ = (x ^ 2 * a) * a := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 a1 a0.le zero_le_one
      _ = 1 := one_mul 1
end
end Rg
