import FixedCoupling.RgCrS8
import FixedCoupling.RgFlA3
/-! # Package PROD, part 4: the bilinear part `P` of the step at the background, in closed form; the covariances for general `a_Δ` -/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
namespace Rg
open sY_Idx
variable {L N : ℕ} [NeZero L]
lemma flP_w_tr (Nc n : ℕ) (σ aD a : ℝ) (x y : norm_Site 4 (L ^ N)) : st_wj Nc L N n σ aD a x y = st_wj Nc L N n σ aD a 0 (y - x) := by
  simp only [st_wj, Matrix.sum_apply, st_Gam, mom_cov, sub_zero]
lemma flP_w_succ (Nc j : ℕ) (σ aD a : ℝ) : st_wj Nc L N (j + 1) σ aD a = st_wj Nc L N j σ aD a + st_Gam Nc L N j σ aD a (cov_Tj L σ (j + 1)) := by
  simp only [st_wj, sum_range_succ]
lemma flP_wGood {P Nc j : ℕ} {σ aD a T : ℝ} (K : mom_Scale P L N j j σ aD a T 1) {n : ℕ} (hn : n ≤ j + 1) :
    crS_Good fun z : norm_Site 4 (L ^ N) => st_wj Nc L N n σ aD a 0 z where
  inv T z := by
    have h : st_CovInv (st_wj Nc L N n σ aD a) := fun S x y => by
      simp only [st_wj, Matrix.sum_apply]
      exact sum_congr rfl fun i _ => stB_Gam_inv _ _ _ _ _ _ S x y
    have h1 := h T 0 z
    have h2 : st_act T z - st_act T 0 = stB_lin (L ^ N) T z := by
      funext i; rw [stB_act_sub, sub_zero]; rfl
    rw [flP_w_tr, h2] at h1; exact h1
  rng z hz := fun i => by
    have h1 : ∃ k ∈ range n, st_Gam Nc L N k σ aD a (cov_Tj L σ (k + 1)) 0 z ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hz (by simp only [st_wj, Matrix.sum_apply]; exact sum_eq_zero hc)
    obtain ⟨k, hk, h2⟩ := h1
    have hkj : k ≤ j := by have := mem_range.1 hk; omega
    have h3 : (cov_len (z - 0) : ℝ) < cov_Tj L σ (k + 1) := by
      by_contra hc
      exact h2 (st_cov_zero (mom_Tj_nonneg (Nat.cast_nonneg L) K.σ0.le k) 0 z (not_lt.1 hc))
    have h4 := (stB_sc K hkj).hT
    have h5 := stB_len z i
    rw [sub_zero] at h3
    have hL : (81 : ℝ) ≤ L := by exact_mod_cast K.hL
    have h6 : (L : ℝ) ^ (k + 1) ≤ L ^ (j + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h7 : (L : ℝ) ^ (j + 1 + 1) ≤ L ^ N := pow_le_pow_right₀ (by linarith) K.hj
    have h8 : (1 : ℝ) ≤ L ^ (j + 1) := one_le_pow₀ (by linarith)
    have h9 : (L : ℝ) ^ (j + 1 + 1) = L * L ^ (j + 1) := by ring
    have h10 : 2 * (|((z i).valMinAbs : ℝ)| + 2) < (L : ℝ) ^ N := by nlinarith
    have : ((2 * (|crS_co i z| + 2) : ℤ) : ℝ) < (((L ^ N : ℕ) : ℤ) : ℝ) := by push_cast; exact h10
    exact_mod_cast this

/-- What the closed form needs of the covariances. -/
structure flP_Cv (w Γ : st_Cov L N) (f f' : norm_Site 4 (L ^ N) → ℝ) (τ : ℝ) : Prop where
  M : 4 < L ^ N
  psd : Γ.PosSemidef
  hf : ∀ x y, w x y = f (y - x)
  hf' : ∀ x y, (w + Γ) x y = f' (y - x)
  G : crS_Good f
  G' : crS_Good f'
  τ : ∀ x, Γ x x = τ

theorem flP_Cv_of {P Nc j : ℕ} {σ aD a : ℝ} (hNc : 2 ≤ Nc) (K : mom_Scale P L N j j σ aD a (cov_Tj L σ (j + 1)) 1) :
    flP_Cv (st_wj Nc L N j σ aD a) (st_Gam Nc L N j σ aD a (cov_Tj L σ (j + 1))) (fun z => st_wj Nc L N j σ aD a 0 z)
      (fun z => st_wj Nc L N (j + 1) σ aD a 0 z)
      (st_wj Nc L N (j + 1) σ aD a (0 : norm_Site 4 (L ^ N)) 0 - st_wj Nc L N j σ aD a (0 : norm_Site 4 (L ^ N)) 0) where
  M := by
    have h1 := K.hL
    have h2 := K.hj
    exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)
  psd := K.psd (cov_cut_f0 hNc) hNc (cov_f0_zero _)
  hf x y := flP_w_tr _ _ _ _ _ x y
  hf' x y := by rw [← flP_w_succ]; exact flP_w_tr _ _ _ _ _ x y
  G := flP_wGood K (by omega)
  G' := flP_wGood K le_rfl
  τ x := by
    have a' := flP_w_tr Nc j σ aD a x x
    have b := flP_w_tr Nc (j + 1) σ aD a x x
    rw [sub_self] at a' b
    rw [← a', ← b, flP_w_succ, Matrix.add_apply]; ring

variable {w Γ : st_Cov L N} {f f' : norm_Site 4 (L ^ N) → ℝ} {τ : ℝ}
theorem flP_PP (h : flP_Cv w Γ f f' τ) (a4 a2 b : ℝ) : ∃ R : ℝ → ℝ, (∀ a2, R a2 = -(48 * a4 ^ 2 * ∑ z, f' z ^ 3 + 12 * a4 * ((a2 + 6 * τ * a4) * ∑ z, f' z ^ 2) +
      2 * (a2 + 6 * τ * a4) ^ 2 * ∑ z, f' z) + (48 * a4 ^ 2 * ∑ z, f z ^ 3 + 12 * a4 * (a2 * ∑ z, f z ^ 2) + 2 * a2 ^ 2 * ∑ z, f z) +
      6 * τ * (36 * a4 ^ 2 * ∑ z, f z ^ 2 + 8 * a4 * a2 * ∑ z, f z)) ∧ ∀ x,
    st_PPb w Γ (crS_V a4 a2 b 0) (crS_V a4 a2 b 0) x four =
      ((36 * a4 ^ 2 * (∑ z, f' z ^ 2 - ∑ z, f z ^ 2) + 8 * a4 * (a2 + 6 * τ * a4) * ∑ z, f' z - 8 * a4 * a2 * ∑ z, f z : ℝ) : ℂ) ∧
    st_PPb w Γ (crS_V a4 a2 b 0) (crS_V a4 a2 b 0) x two = ((-R a2 + 12 * a4 * b * (∑ z, f' z * crS_lap f' z - ∑ z, f z * crS_lap f z) : ℝ) : ℂ) := by
  refine ⟨_, fun _ => rfl, fun x => ?_⟩
  have key := crS_Vp (j := 0) h.M h.psd h.hf h.hf' h.G h.G' τ h.τ a4 a2 b
  have hM3 : 3 ≤ L ^ N := by have := h.M; omega
  have hV : st_Vh w (crS_V a4 a2 b 0) (0 : st_Act L N 0) = crS_V a4 a2 b 0 := by rw [st_Vh, stF_Q_zero, sub_zero]
  have k4 := congrFun (congrFun key x) four
  have k2 := congrFun (congrFun key x) two
  rw [flA_oV _ _ _ _ _ x (by simp), crS_K0, hV, Pi.sub_apply, Pi.sub_apply, crS_EV hM3 h.psd τ h.τ] at k4 k2
  simp only [st_gN, crS_V, sub_zero] at k4 k2
  constructor
  · push_cast at k4 ⊢; linear_combination -k4
  · push_cast at k2 ⊢; linear_combination -k2

/-- The derivative of `P_V` at the background in the direction `φ²`. -/
theorem flP_PL (h : flP_Cv w Γ f f' τ) (b1 : ∀ A B C : st_Pot L N, st_PPb w Γ (A + B) C = st_PPb w Γ A C + st_PPb w Γ B C)
    (b2 : ∀ A B C : st_Pot L N, st_PPb w Γ A (B + C) = st_PPb w Γ A B + st_PPb w Γ A C) (a4 a2 b : ℝ) (x) :
    let T : st_Pot L N := crS_V 0 1 0 0
    let P := st_PPb w Γ (crS_V a4 a2 b 0) T + st_PPb w Γ T (crS_V a4 a2 b 0)
    P x four = ((8 * a4 * (∑ z, f' z - ∑ z, f z) : ℝ) : ℂ) ∧
    P x two = ((12 * a4 * (∑ z, f' z ^ 2 - ∑ z, f z ^ 2) + 4 * (a2 + 6 * τ * a4) * ∑ z, f' z - 4 * a2 * ∑ z, f z - 48 * τ * a4 * ∑ z, f z : ℝ) : ℂ) := by
  intro T P
  set A : st_Pot L N := crS_V a4 a2 b 0 with hA
  have e : crS_V a4 (a2 + 1) b 0 = A + T := by
    funext x S; cases S <;> simp [hA, T, crS_V]
  have pol : P = st_PPb w Γ (A + T) (A + T) - st_PPb w Γ A A - st_PPb w Γ T T := by
    rw [b1, b2, b2]; simp only [P]; abel
  obtain ⟨R1, r1, k1⟩ := flP_PP h a4 (a2 + 1) b
  obtain ⟨R2, r2, k2⟩ := flP_PP h a4 a2 b
  obtain ⟨R3, r3, k3⟩ := flP_PP h 0 1 0
  rw [e, r1] at k1
  rw [r2] at k2
  rw [r3] at k3
  rw [pol]
  have a2' : ∀ S, st_PPb w Γ A A x S = st_PPb w Γ (crS_V a4 a2 b 0) (crS_V a4 a2 b 0) x S := fun _ => rfl
  have a3 : ∀ S, st_PPb w Γ T T x S = st_PPb w Γ (crS_V 0 1 0 0) (crS_V 0 1 0 0) x S := fun _ => rfl
  constructor
  · rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, (k1 x).1, a2', (k2 x).1, a3, (k3 x).1]; push_cast; ring
  · rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, (k1 x).2, a2', (k2 x).2, a3, (k3 x).2]; push_cast; ring
end Rg
