module

public import DSTriviality.ModeTv
public import DSTriviality.SrcGhs

/-!
# The other modes in a given field of the lowest mode

The model with the mass term `a = t - β` in the source `m g`, `g = H u + τ f°`, where `f°` is the part of `f` orthogonal to the lowest mode `u`.
`uu_nu`: the lowest mode is massive in this model.  `mean_bd`, `dd_le`: the mean `M` solves `M = G₀ (g + a M)` up to a small error.
`perp`: so its part orthogonal to `u` is `τ q`, `q = (-Δ)⁻¹ f°`.  `cond`: the exponential moments of `ψ(f)` are close to those of a Gaussian variable with the variance `(f°, q)`.
-/

@[expose] public section

open MeasureTheory Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.Light1

open PhiFour
open Weak4 (ls ls_tame npow_tame newman0)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma avH_exp (l b : ι → ℝ) (K : Matrix ι ι ℝ) (h c : ι → ℝ) : avH l b K h (fun φ => exp (ls c φ)) = ZH l b K (h + c) / ZH l b K h := by
  have el : ∀ (c : ι → ℝ) φ, ls c φ = Src.lin c φ := fun _ _ => rfl
  unfold avH Zs ZH
  simp only [el, Src.lin_add, exp_add, one_mul]
  simp only [mul_comm (exp (Src.lin c _)) (exp (Src.lin h _))]

/-! ### The projection -/

/-- The part orthogonal to `u`. -/
noncomputable def pr (m u f : ι → ℝ) (x : ι) : ℝ := f x - (∑ z, m z * (u z * f z)) / (∑ z, m z) * u x

section proj
variable {m : ι → ℝ} {G0 : ι → ι → ℝ} {ρ : ι → ℝ} {A : Finset ι} {e B κ c V1 V2 θ : ℝ} {u : ι → ℝ}

lemma pr_add (f g : ι → ℝ) (x : ι) : pr m u (fun z => f z + g z) x = pr m u f x + pr m u g x := by
  unfold pr; simp only [mul_add, sum_add_distrib]; ring
lemma pr_smul (r : ℝ) (f : ι → ℝ) (x : ι) : pr m u (fun z => r * f z) x = r * pr m u f x := by
  unfold pr
  have : ∑ z, m z * (u z * (r * f z)) = r * ∑ z, m z * (u z * f z) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this]; ring

variable (L : Low m G0 ρ A e B κ c V1 V2) (M : Mode m G0 A e B κ c V1 V2 u θ)
include L M

lemma pr_u (x : ι) : pr m u u x = 0 := by
  have : ∑ z, m z * (u z * u z) = ∑ z, m z := by rw [← M.nrm]; exact sum_congr rfl fun _ _ => by ring
  unfold pr; rw [this, div_self L.V0.ne']; ring

lemma pr_orth (f : ι → ℝ) : ∑ x, m x * (u x * pr m u f x) = 0 := by
  have : ∀ k : ℝ, ∑ x, m x * (u x * (f x - k * u x)) = ∑ x, m x * (u x * f x) - k * ∑ x, m x * u x ^ 2 := fun k => by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  unfold pr; rw [this, M.nrm, div_mul_cancel₀ _ L.V0.ne', sub_self]

lemma pr_ap (f : ι → ℝ) (x : ι) : pr m u (ap m G0 f) x = ap m G0 (pr m u f) x := by
  have h : ∑ z, m z * (u z * ap m G0 f z) = θ * ∑ z, m z * (u z * f z) := by
    rw [ap_symm L.s0, mul_sum]; exact sum_congr rfl fun z _ => by rw [M.eig]; ring
  have : ap m G0 (pr m u f) x = ap m G0 f x - (∑ z, m z * (u z * f z)) / (∑ z, m z) * (θ * u x) := by
    rw [← M.eig]; unfold pr; rw [ap_sub, ap_smul]
  rw [this]; unfold pr; rw [h]; ring

lemma pr_pr (f : ι → ℝ) (x : ι) : pr m u (pr m u f) x = pr m u f x := by
  have := pr_orth L M f
  change pr m u f x - (∑ z, m z * (u z * pr m u f z)) / (∑ z, m z) * u x = _
  rw [this]; ring

/-- `(f°, g) = (f°, g°)`. -/
lemma pr_pair (f g : ι → ℝ) : ∑ x, m x * (pr m u f x * g x) = ∑ x, m x * (pr m u f x * pr m u g x) := by
  have := pr_orth L M f
  have e : ∀ k : ℝ, ∑ x, m x * (pr m u f x * (g x - k * u x)) = ∑ x, m x * (pr m u f x * g x) - k * ∑ x, m x * (u x * pr m u f x) := fun k => by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  have h := e ((∑ z, m z * (u z * g z)) / ∑ z, m z)
  rw [this, mul_zero, sub_zero] at h
  exact h.symm

lemma pr_L1 (f : ι → ℝ) : L1 m (pr m u f) ≤ (1 + Cu B V2 ^ 2) * L1 m f := by
  have V0 := L.V0; have C0 := L.Cu0; have n := L1_nn L.m0 f
  set k := (∑ z, m z * (u z * f z)) / (∑ z, m z) with hk
  have k1 : |k| * ∑ z, m z ≤ Cu B V2 * L1 m f := by
    rw [hk, abs_div, abs_of_pos V0, div_mul_cancel₀ _ V0.ne']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold L1; rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (L.m0 z), abs_of_nonneg (M.u0 z)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (M.bd z) (abs_nonneg (f z))) (L.m0 z).le
    linarith
  have h : L1 m (pr m u f) ≤ L1 m f + |k| * ∑ z, m z * Cu B V2 := by
    unfold L1; rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have a : |pr m u f x| ≤ |f x| + |k| * Cu B V2 := by
      unfold pr
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (M.u0 x)]; exact mul_le_mul_of_nonneg_left (M.bd x) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left a (L.m0 x).le
    linarith
  rw [← sum_mul] at h
  have := mul_le_mul_of_nonneg_right k1 C0
  linarith

/-- The size of `f°` in units of `u`. -/
noncomputable def Fu (B V2 F : ℝ) : ℝ := F * (2 + Cu B V2)

lemma pr_le {f : ι → ℝ} {F : ℝ} (hf : ∀ x, |f x| ≤ F) (h0 : ∀ x, u x < 1 / 2 → f x = 0) (x : ι) : |pr m u f x| ≤ Fu B V2 F * u x := by
  have V0 := L.V0; have C0 := L.Cu0; have ux := M.u0 x
  have F0 : 0 ≤ F := (abs_nonneg _).trans (hf x)
  have k1 : |(∑ z, m z * (u z * f z)) / (∑ z, m z)| ≤ F * Cu B V2 := by
    rw [abs_div, abs_of_pos V0, div_le_iff₀ V0]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (L.m0 z), abs_of_nonneg (M.u0 z)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul (M.bd z) (hf z) (abs_nonneg _) C0) (L.m0 z).le
    linarith
  have k2 : |f x| ≤ F * 2 * u x := by
    rcases lt_or_ge (u x) (1 / 2) with hx | hx
    · rw [h0 x hx, abs_zero]; positivity
    · have := mul_le_mul_of_nonneg_left hx F0
      have := hf x; linarith
  unfold pr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ux]
  have := mul_le_mul_of_nonneg_right k1 ux
  unfold Fu; linarith
end proj

variable {lam : ℝ} {m b : ι → ℝ} {J : Matrix ι ι ℝ} {ρ : ι → ℝ} {A : Finset ι} {e B κ c V1 V2 : ℝ} {u : ι → ℝ} {θ X : ℝ}

namespace Bs
variable (H : Bs lam m b J ρ A e B κ c V1 V2 u θ X)
include H

/-! ### The lowest mode is massive -/

/-- The constant for the critical mass. -/
noncomputable def _root_.DSTriviality.Light1.Kw (B κ c V1 V2 M S : ℝ) : ℝ := Cu B V2 ^ 2 * (kd B V1 V2 * (V2 + V2 ^ 2)) * (1 + kT B c V1 V2 * (1 + M)) ^ 2 / S

lemma crit_t {t M S : ℝ} (t0 : 0 ≤ t) (t3 : t ≤ 3) (h1 : 4 * e * V2 * (1 + kk B V1 V2) ≤ 1) (hX : √lam * (X + 1) ≤ 1) (S0 : 0 < S) (hS : S ≤ sg lam m b J u t 0) (hM : sg lam m b J u t 0 ≤ M) :
    t * θ - 1 ≤ √lam * Kw B κ c V1 V2 M S := by
  unfold sg at hS hM
  rw [sub_zero] at hS hM
  have T := H.sys t0 t3 le_rfl zero_le_one
  have w := T.ward
  have d := T.uu_del.2
  have s := T.sums.1
  have l := H.lamT t0 t3 le_rfl zero_le_one h1 hX hM
  have r0 : 0 < √lam := sqrt_pos.2 H.l0
  have kd0 := T.kd0; have V20 := H.L.V20; have T0 := T.T0; have P1 := T.P1; have X0 := H.X0; have l0 := H.l0
  set uu0 := uu m u (GG lam m b J u t 0) with huu
  have u0 : 0 < uu0 := pos_of_mul_pos_right (S0.trans_le hS) r0.le
  have q1 : lam * (X + (1 + tt m (GG lam m b J u t 0))) * (1 + tt m (GG lam m b J u t 0)) ≤ (1 + kT B c V1 V2 * (1 + M)) ^ 2 := by
    refine le_trans ?_ l
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg l0.le (by linarith))
  set N := Cu B V2 ^ 2 * (kd B V1 V2 * (V2 + V2 ^ 2)) * (1 + kT B c V1 V2 * (1 + M)) ^ 2 with hN
  have N0 : 0 ≤ N := by positivity
  have h2 : uu m u (del m u (S2 (fun x => lam * m x) b J) (GG lam m b J u t 0) θ t 0) ≤ N := by
    refine d.trans ?_
    rw [hN, mul_assoc]
    exact mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left q1 (by positivity))) (sq_nonneg _)
  rw [w, add_zero] at h2
  have h3 : (t * θ - 1) * uu0 ≤ N := by have := mul_nonneg T.θ0 H.L.V0.le; linarith
  have h4 : N ≤ √lam * Kw B κ c V1 V2 M S * uu0 := by
    have : √lam * Kw B κ c V1 V2 M S * uu0 = N * (√lam * uu0 / S) := by unfold Kw; rw [← hN]; ring
    rw [this]
    exact le_mul_of_one_le_right N0 ((one_le_div S0).2 hS)
  exact le_of_mul_le_mul_right (h3.trans h4) u0

/-- **The second moment of the lowest mode in the massive model.** -/
lemma uu_nu {t β K : ℝ} (β0 : 0 < β) (β1 : β ≤ 1) (tb : β ≤ t) (t3 : t ≤ 3) (ht : t * θ - 1 ≤ K) (hK : 8 * K ≤ β) : uu m u (GG lam m b J u (t - β) 0) ≤ 8 * V2 / β := by
  have T := H.sys (a := t - β) (β := 0) (sub_nonneg.2 tb) (by linarith) le_rfl zero_le_one
  have w := T.ward
  have n := T.uu_del.1
  rw [w, add_zero] at n
  have t1 : 1 / 4 ≤ θ := by have := H.M.t1; have := H.e1; linarith
  have uu0 : 0 ≤ uu m u (GG lam m b J u (t - β) 0) := by unfold GG; rw [← H.avg_lo]; exact avg_nonneg' H.hl _ fun _ => sq_nonneg _
  have a1 : (t - β) * θ - 1 ≤ -(β / 8) := by nlinarith
  have a2 := mul_le_mul_of_nonneg_right a1 uu0
  have a3 : θ * ∑ x, m x ≤ V2 := (mul_le_of_le_one_left H.L.V0.le T.θ1).trans H.L.vol2
  rw [le_div_iff₀ β0]; linarith

/-- The constant for the sum of the two-point function. -/
noncomputable def _root_.DSTriviality.Light1.Cp (B c V1 V2 : ℝ) : ℝ := 1 + kT B c V1 V2 * (1 + 8 * V2)

lemma Cp1 : 1 ≤ Cp B c V1 V2 := by have := H.kT0; have := H.L.V20; unfold Cp; exact le_add_of_nonneg_right (by positivity)

/-- What is assumed for the massive model. -/
structure _root_.DSTriviality.Light1.Ma (lam : ℝ) (m b : ι → ℝ) (J : Matrix ι ι ℝ) (u : ι → ℝ) (e B κ c V1 V2 a β : ℝ) : Prop where
  β0 : 0 < β
  β1 : β ≤ 1
  a0 : 0 ≤ a
  a3 : a ≤ 3
  h1 : 4 * e * V2 * (1 + kk B V1 V2) ≤ 1
  sm : Sm B κ V1 V2 e a
  uu : uu m u (GG lam m b J u a 0) ≤ 8 * V2 / β

variable {a β : ℝ} (N : Ma lam m b J u e B κ c V1 V2 a β)
include N

lemma P_nu : 1 + tt m (GG lam m b J u a 0) ≤ Cp B c V1 V2 / β := by
  have T := H.sys N.a0 N.a3 (β := 0) le_rfl zero_le_one
  have h := T.tot_le N.h1
  have k := H.kT0
  have b0 := N.β0
  have i : 1 ≤ 1 / β := (one_le_div b0).2 N.β1
  have h2 := mul_le_mul_of_nonneg_left (add_le_add i N.uu) k
  have : Cp B c V1 V2 / β = 1 / β + kT B c V1 V2 * (1 / β + 8 * V2 / β) := by unfold Cp; field_simp
  rw [this]
  linarith

/-- The bound for the means. -/
noncomputable def _root_.DSTriviality.Light1.Sb (B c V1 V2 β W : ℝ) : ℝ := W * (kb B V1 V2 * (Cp B c V1 V2 / β))

lemma W_le {W : ℝ} (W0 : 0 ≤ W) : W ≤ Sb B c V1 V2 β W := by
  have T := H.sys N.a0 N.a3 (β := 0) le_rfl zero_le_one
  refine le_mul_of_one_le_right W0 ?_
  have h1 : 1 ≤ kb B V1 V2 := by have := T.kk0; have := H.L.B0; have := H.L.V20; have : 0 ≤ 9 * B * V2 := by positivity
                                 unfold kb; linarith
  have h2 : 1 ≤ Cp B c V1 V2 / β := (one_le_div N.β0).2 (N.β1.trans H.Cp1)
  exact one_le_mul_of_one_le_of_one_le h1 h2

lemma nnv (x y : ι) (_ : x ≠ y) : 0 ≤ (J + vb m u a 0) x y := add_nonneg (H.J0 x y) (H.vb_nn N.a0 le_rfl x y)

variable {g : ι → ℝ} {W : ℝ} (g0 : ∀ x, 0 ≤ g x) (gW : ∀ x, g x ≤ W)
include g0 gW

/-- The mean in the source `m g`. -/
noncomputable def _root_.DSTriviality.Light1.Mn (lam : ℝ) (m b : ι → ℝ) (J : Matrix ι ι ℝ) (u : ι → ℝ) (a : ℝ) (g : ι → ℝ) : ι → ℝ := mH (fun x => lam * m x) b (J + vb m u a 0) fun x => m x * g x

lemma mean_bd (x : ι) : 0 ≤ Mn lam m b J u a g x ∧ Mn lam m b J u a g x ≤ Sb B c V1 V2 β W := by
  have T := H.sys N.a0 N.a3 (β := 0) le_rfl zero_le_one
  have h0 : ∀ x, 0 ≤ m x * g x := fun x => mul_nonneg (H.L.m0 x).le (g0 x)
  have W0 : 0 ≤ W := (g0 x).trans (gW x)
  refine ⟨mH_nn H.hl (H.nnv N) h0 x, (mH_le H.hl (H.nnv N) h0 x).trans ?_⟩
  have h1 : ∑ z, S2 (fun x => lam * m x) b (J + vb m u a 0) x z * (m z * g z) ≤ W * br m (GG lam m b J u a 0) x := by
    unfold br; rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have := mul_le_mul_of_nonneg_left (gW z) (mul_nonneg (H.L.m0 z).le (T.D.p x z))
    rw [T.D.s z x]
    unfold GG at this ⊢
    linarith
  refine h1.trans (mul_le_mul_of_nonneg_left ((T.br_P x).trans ?_) W0)
  exact mul_le_mul_of_nonneg_left (H.P_nu N) T.kb0

/-- The defect of the equation for the mean. -/
noncomputable def _root_.DSTriviality.Light1.df1 (lam : ℝ) (m b : ι → ℝ) (J : Matrix ι ι ℝ) (u : ι → ℝ) (a : ℝ) (g : ι → ℝ) (x : ι) : ℝ :=
  ap m (S2 (fun x => lam * m x) b J) (fun z => g z + a * Mn lam m b J u a g z) x - Mn lam m b J u a g x

/-- Its bound. -/
noncomputable def _root_.DSTriviality.Light1.Dd (lam B c V1 V2 X β W : ℝ) : ℝ :=
  lam * ((3 * X + 3 * (3 * B + kg B V1 V2) * (Cp B c V1 V2 / β) + 4 * Sb B c V1 V2 β W ^ 2) * (6 * Sb B c V1 V2 β W))

lemma dd_le (x : ι) : 0 ≤ df1 lam m b J u a g x ∧ df1 lam m b J u a g x ≤ Dd lam B c V1 V2 X β W := by
  have T := H.sys N.a0 N.a3 (β := 0) le_rfl zero_le_one
  have m0 := fun x => (H.L.m0 x).le
  have h0 : ∀ x, 0 ≤ m x * g x := fun x => mul_nonneg (m0 x) (g0 x)
  have W0 : 0 ≤ W := (g0 x).trans (gW x)
  have hv := H.vb_nn N.a0 (β := 0) le_rfl
  have hs := vb_s (m := m) (u := u) a 0
  have M0 := fun x => (H.mean_bd N g0 gW x).1
  have M1 := fun x => (H.mean_bd N g0 gW x).2
  have WS := H.W_le N W0
  have a0 := N.a0; have a3 := N.a3; have B0 := H.L.B0; have kg0 := T.kg0; have X0 := H.X0; have b0 := N.β0; have l0 := H.l0
  have Cp0 : 0 ≤ Cp B c V1 V2 / β := div_nonneg (zero_le_one.trans H.Cp1) b0.le
  set S := Sb B c V1 V2 β W with hS
  have S0 : 0 ≤ S := W0.trans WS
  set G0 := S2 (fun x => lam * m x) b J with hG0
  set M := Mn lam m b J u a g with hM
  have p0 : ∀ x z, 0 ≤ G0 x z := H.L.p0
  -- `sH`
  have eS : ∀ z, sH (fun x => lam * m x) b J (vb m u a 0) (fun x => m x * g x) z = m z * (g z + a * M z) := fun z => by
    unfold sH
    have : ∑ z', vb m u a 0 z z' * M z' = a * m z * M z := by
      have : ∀ z', vb m u a 0 z z' * M z' = if z = z' then a * m z * M z' else 0 := fun z' => by unfold vb; rw [Matrix.of_apply]; split_ifs <;> ring
      simp only [this, sum_ite_eq, mem_univ, if_true]
    refine (congrArg _ this).trans ?_; ring
  have e1 : ∀ x, ∑ z, G0 x z * sH (fun x => lam * m x) b J (vb m u a 0) (fun x => m x * g x) z = ap m G0 (fun z => g z + a * M z) x := fun x => by
    simp only [eS]; unfold ap; exact sum_congr rfl fun _ _ => by ring
  have h1 := src_SL (b := b) H.hl H.J0 H.Js hv hs h0 x
  rw [e1] at h1
  have h2 : ap m G0 (fun z => g z + a * M z) x - M x ≤ ∑ w, G0 x w * (lam * m w * kH (fun x => lam * m x) b J (vb m u a 0) (fun x => m x * g x) w) * (ap m G0 (fun z => g z + a * M z) w + 2 * M w) := by
    have h := src_D (b := b) H.hl H.J0 H.Js hv hs h0 x
    simp only [← hG0] at h
    simp only [e1] at h
    exact h
  refine ⟨sub_nonneg.2 h1, h2.trans ?_⟩
  -- the local factor
  have k1 : ∀ w, kH (fun x => lam * m x) b J (vb m u a 0) (fun x => m x * g x) w ≤ 3 * X + 3 * (3 * B + kg B V1 V2) * (Cp B c V1 V2 / β) + 4 * S ^ 2 := fun w => by
    have cv := fun z => cov_le (b := b) H.hl (H.nnv N) h0 z w
    have e2 : kH (fun x => lam * m x) b J (vb m u a 0) (fun x => m x * g x) w = ∑ z, m z * (G0 w z * (a * avH (fun x => lam * m x) b (J + vb m u a 0) (fun x => m x * g x) (fun φ => φ z * φ w) + g z * M w)) := by
      unfold kH
      refine sum_congr rfl fun z _ => ?_
      have : ∀ z', vb m u a 0 z z' * avH (fun x => lam * m x) b (J + vb m u a 0) (fun x => m x * g x) (fun φ => φ z' * φ w) = if z = z' then a * m z * avH (fun x => lam * m x) b (J + vb m u a 0) (fun x => m x * g x) (fun φ => φ z' * φ w) else 0 := fun z' => by
        unfold vb; rw [Matrix.of_apply]; split_ifs <;> ring
      simp only [this, sum_ite_eq, mem_univ, if_true]
      change G0 w z * (a * m z * _ + m z * g z * M w) = _
      ring
    rw [e2]
    calc _ ≤ ∑ z, (3 * (m z * (G0 w z * GG lam m b J u a 0 z w)) + m z * G0 w z * (4 * S ^ 2)) := by
          refine sum_le_sum fun z _ => ?_
          have c1 : avH (fun x => lam * m x) b (J + vb m u a 0) (fun x => m x * g x) (fun φ => φ z * φ w) ≤ GG lam m b J u a 0 z w + S ^ 2 := by
            have h := cv z
            have : M z * M w ≤ S * S := mul_le_mul (M1 z) (M1 w) (M0 w) S0
            change _ - M z * M w ≤ GG lam m b J u a 0 z w at h
            rw [sq]; linarith
          have p1 := T.D.p z w
          have c2 : a * avH (fun x => lam * m x) b (J + vb m u a 0) (fun x => m x * g x) (fun φ => φ z * φ w) ≤ 3 * (GG lam m b J u a 0 z w + S ^ 2) :=
            (mul_le_mul_of_nonneg_left c1 a0).trans (mul_le_mul_of_nonneg_right a3 (by positivity))
          have c3 : g z * M w ≤ S * S := mul_le_mul ((gW z).trans WS) (M1 w) (M0 w) S0
          have := mul_le_mul_of_nonneg_left (add_le_add c2 c3) (mul_nonneg (m0 z) (p0 w z))
          refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
      _ = 3 * Propagator.cmp m G0 (GG lam m b J u a 0) w w + (∑ z, m z * G0 w z) * (4 * S ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, sum_mul]; rfl
      _ ≤ _ := by
          have h1 := (T.c0G w w).2
          have h2 := H.dg w
          have h3 := mul_le_mul_of_nonneg_left (H.P_nu N) (by positivity : 0 ≤ 3 * B + kg B V1 V2)
          have h4 := mul_le_mul_of_nonneg_right (T.up w) (by positivity : 0 ≤ 4 * S ^ 2)
          linarith
  have k2 : ∀ w, 0 ≤ ap m G0 (fun z => g z + a * M z) w ∧ ap m G0 (fun z => g z + a * M z) w ≤ 4 * S := fun w => by
    refine ⟨ap_nn H.L.m0 p0 (fun z => add_nonneg (g0 z) (mul_nonneg a0 (M0 z))) w, ?_⟩
    calc _ ≤ ∑ z, m z * (G0 w z * (4 * S)) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by have := mul_le_mul a3 (M1 z) (M0 z) (by norm_num); have := gW z; linarith) (p0 w z)) (m0 z)
      _ = (∑ z, m z * G0 w z) * (4 * S) := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ 1 * (4 * S) := mul_le_mul_of_nonneg_right (T.up w) (by positivity)
      _ = _ := one_mul _
  set k := 3 * X + 3 * (3 * B + kg B V1 V2) * (Cp B c V1 V2 / β) + 4 * S ^ 2 with hk
  have k0 : 0 ≤ k := by positivity
  calc _ ≤ ∑ w, (m w * G0 x w) * (lam * (k * (6 * S))) := by
        refine sum_le_sum fun w _ => ?_
        have h := mul_le_mul (k1 w) (show ap m G0 (fun z => g z + a * M z) w + 2 * M w ≤ 6 * S by have := (k2 w).2; have := M1 w; linarith) (by have := (k2 w).1; have := M0 w; linarith) k0
        have := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg (m0 w) (p0 x w)) l0.le)
        refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
    _ = (∑ w, m w * G0 x w) * (lam * (k * (6 * S))) := by rw [sum_mul]
    _ ≤ 1 * (lam * (k * (6 * S))) := mul_le_mul_of_nonneg_right (T.up x) (by positivity)
    _ = _ := by rw [one_mul]; rfl

/-- **The part of the mean orthogonal to `u`.** -/
lemma perp {q f : ι → ℝ} {τ H0 : ℝ} (hg : ∀ x, g x = H0 * u x + τ * pr m u f x) :
    L1 m (fun x => pr m u (Mn lam m b J u a g) x - τ * pr m u q x)
      ≤ CI B κ V2 * ((1 + Cu B V2 ^ 2) * (V2 * Dd lam B c V1 V2 X β W + |τ| * L1 m fun x => q x - a * ap m (S2 (fun x => lam * m x) b J) q x - ap m (S2 (fun x => lam * m x) b J) f x)) := by
  have T := H.sys N.a0 N.a3 (β := 0) le_rfl zero_le_one
  have L := H.L; have MM := H.M
  set G0 := S2 (fun x => lam * m x) b J with hG0
  set M := Mn lam m b J u a g with hM
  have orth : ∑ x, m x * (u x * (pr m u M x - τ * pr m u q x)) = 0 := by
    have h1 := pr_orth L MM M
    have h2 := pr_orth L MM q
    have : ∑ x, m x * (u x * (pr m u M x - τ * pr m u q x)) = ∑ x, m x * (u x * pr m u M x) - τ * ∑ x, m x * (u x * pr m u q x) := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [this, h1, h2]; ring
  have h := L.inv MM (by linarith [H.e1]) N.a0 N.a3 le_rfl N.sm orth
  have CI0 : 0 ≤ CI B κ V2 := by have := L.k0; have := L.Cu0; unfold CI; positivity
  refine h.trans (mul_le_mul_of_nonneg_left ?_ CI0)
  set d := df1 lam m b J u a g with hd
  set w : ι → ℝ := fun x => q x - a * ap m G0 q x - ap m G0 f x with hw
  have key : ∀ x, pr m u M x - τ * pr m u q x - a * ap m G0 (fun x => pr m u M x - τ * pr m u q x) x = pr m u (fun x => (-1) * d x + (-τ) * w x) x := fun x => by
    have e1 : ap m G0 (fun x => pr m u M x - τ * pr m u q x) x = pr m u (ap m G0 M) x - τ * pr m u (ap m G0 q) x := by rw [ap_sub, ap_smul, pr_ap L MM, pr_ap L MM]
    have e2 : ∀ x, d x = H0 * θ * u x + τ * ap m G0 (pr m u f) x + a * ap m G0 M x - M x := fun x => by
      have : ap m G0 (fun z => g z + a * M z) x = H0 * θ * u x + τ * ap m G0 (pr m u f) x + a * ap m G0 M x := by
        have : (fun z => g z + a * M z) = fun z => (H0 * u z + τ * pr m u f z) + a * M z := funext fun z => by rw [hg]
        rw [this, ap_add, ap_add, ap_smul, ap_smul, ap_smul, MM.eig]; ring
      rw [← this]; rfl
    have e3 : (fun x => (-1) * d x + (-τ) * w x) = fun x => ((-(H0 * θ)) * u x + (-τ) * ap m G0 (pr m u f) x) + ((-a) * ap m G0 M x + (1 * M x + ((-τ) * q x + (τ * a * ap m G0 q x + τ * ap m G0 f x)))) := funext fun x => by
      rw [e2]; simp only [hw]; ring
    rw [e1, e3]
    simp only [pr_add, pr_smul]
    rw [pr_u L MM]
    have e4 : pr m u (ap m G0 (pr m u f)) x = pr m u (ap m G0 f) x := by rw [pr_ap L MM, pr_ap L MM]; congr 1; ext z; exact pr_pr L MM f z
    rw [e4]; ring
  have e5 : L1 m (fun x => pr m u M x - τ * pr m u q x - a * ap m G0 (fun x => pr m u M x - τ * pr m u q x) x) = L1 m (pr m u fun x => (-1) * d x + (-τ) * w x) := by
    unfold L1; exact sum_congr rfl fun x _ => by dsimp only; rw [key]
  refine (le_of_eq e5).trans ((pr_L1 L MM _).trans (mul_le_mul_of_nonneg_left ((L1_add L.m0 _ _).trans (add_le_add ?_ ?_)) (by positivity)))
  · rw [L1_smul, abs_neg, abs_one, one_mul]
    obtain ⟨x0⟩ := L.ne
    have D0 : 0 ≤ Dd lam B c V1 V2 X β W := (H.dd_le N g0 gW x0).1.trans (H.dd_le N g0 gW x0).2
    calc L1 m d ≤ ∑ x, m x * Dd lam B c V1 V2 X β W := L1_mono L.m0 fun x => by rw [abs_of_nonneg (H.dd_le N g0 gW x).1]; exact (H.dd_le N g0 gW x).2
      _ = (∑ x, m x) * Dd lam B c V1 V2 X β W := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right L.vol2 D0
  · rw [L1_smul, abs_neg]

omit g0 gW in
set_option maxHeartbeats 1000000 in
/-- **Exponential moments in the given field.** -/
theorem cond {f q : ι → ℝ} {F H0 : ℝ} (hf : ∀ x, |f x| ≤ F) (hfA : ∀ x, u x < 1 / 2 → f x = 0) (hH : Fu B V2 F ≤ H0) :
    |log (avH (fun x => lam * m x) b (J + vb m u a 0) (fun x => m x * (H0 * u x)) fun φ => exp (ls (fun x => m x * pr m u f x) φ)) - (∑ x, m x * (pr m u f x * q x)) / 2|
      ≤ Fu B V2 F * Cu B V2 * (CI B κ V2 * ((1 + Cu B V2 ^ 2) * (V2 * Dd lam B c V1 V2 X β (2 * H0 * Cu B V2) + L1 m fun x => q x - a * ap m (S2 (fun x => lam * m x) b J) q x - ap m (S2 (fun x => lam * m x) b J) f x))) := by
  have L := H.L; have MM := H.M
  have pf := pr_le L MM hf hfA
  have F0 : 0 ≤ F := by obtain ⟨x0⟩ := L.ne; exact (abs_nonneg _).trans (hf x0)
  have Fu0 : 0 ≤ Fu B V2 F := by have := L.Cu0; unfold Fu; positivity
  have H00 : 0 ≤ H0 := Fu0.trans hH
  have CI0 : 0 ≤ CI B κ V2 := by have := L.k0; have := L.Cu0; unfold CI; positivity
  set f' := pr m u f with hf'
  set gτ : ℝ → ι → ℝ := fun τ x => H0 * u x + τ * f' x with hgτ
  set l : ι → ℝ := fun x => lam * m x with hl
  set K := J + vb m u a 0 with hK
  set E := Fu B V2 F * Cu B V2 * (CI B κ V2 * ((1 + Cu B V2 ^ 2) * (V2 * Dd lam B c V1 V2 X β (2 * H0 * Cu B V2) + L1 m fun x => q x - a * ap m (S2 (fun x => lam * m x) b J) q x - ap m (S2 (fun x => lam * m x) b J) f x))) with hE
  set Q := ∑ x, m x * (f' x * q x) with hQ
  have g0 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ x, 0 ≤ gτ τ x ∧ gτ τ x ≤ 2 * H0 * Cu B V2 := fun τ τ0 τ1 x => by
    have u0 := MM.u0 x
    have h1 : |τ * f' x| ≤ H0 * u x := by
      rw [abs_mul, abs_of_nonneg τ0]
      calc _ ≤ 1 * (Fu B V2 F * u x) := mul_le_mul τ1 (pf x) (abs_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hH u0
    have h2 := abs_le.1 h1
    have h3 := mul_le_mul_of_nonneg_left (MM.bd x) H00
    simp only [hgτ]; constructor <;> linarith
  -- the derivative of the free energy
  set Λ : ℝ → ℝ := fun τ => log (ZH l b K ((fun x => m x * (H0 * u x)) + τ • fun x => m x * f' x)) with hΛ
  have src : ∀ τ : ℝ, ((fun x => m x * (H0 * u x)) + τ • fun x => m x * f' x) = fun x => m x * gτ τ x := fun τ => by
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgτ]; ring
  have dΛ : ∀ τ, HasDerivAt Λ (∑ x, m x * (f' x * Mn lam m b J u a (gτ τ) x)) τ := fun τ => by
    refine (log_ZH (b := b) (K := K) H.hl (fun x => m x * (H0 * u x)) (fun x => m x * f' x) τ).congr_deriv ?_
    rw [src]; exact sum_congr rfl fun x _ => by unfold Mn; ring
  have est : ∀ τ, 0 ≤ τ → τ ≤ 1 → |∑ x, m x * (f' x * Mn lam m b J u a (gτ τ) x) - τ * Q| ≤ E := fun τ τ0 τ1 => by
    have h := H.perp N (fun x => (g0 τ τ0 τ1 x).1) (fun x => (g0 τ τ0 τ1 x).2) (q := q) (f := f) (τ := τ) (H0 := H0) fun x => rfl
    have e : ∑ x, m x * (f' x * Mn lam m b J u a (gτ τ) x) - τ * Q = ∑ x, m x * (f' x * (pr m u (Mn lam m b J u a (gτ τ)) x - τ * pr m u q x)) := by
      have h1 := pr_pair L MM f (Mn lam m b J u a (gτ τ))
      have h2 := pr_pair L MM f q
      rw [hQ, hf', h1, h2, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have b1 : ∑ x, |m x * (f' x * (pr m u (Mn lam m b J u a (gτ τ)) x - τ * pr m u q x))| ≤ Fu B V2 F * Cu B V2 * L1 m fun x => pr m u (Mn lam m b J u a (gτ τ)) x - τ * pr m u q x := by
      unfold L1; rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_mul, abs_of_pos (L.m0 x)]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((pf x).trans (mul_le_mul_of_nonneg_left (MM.bd x) Fu0)) (abs_nonneg (pr m u (Mn lam m b J u a (gτ τ)) x - τ * pr m u q x))) (L.m0 x).le
      linarith
    refine b1.trans (mul_le_mul_of_nonneg_left (h.trans ?_) (mul_nonneg Fu0 L.Cu0))
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)) CI0
    rw [abs_of_nonneg τ0]
    exact mul_le_of_le_one_left (L1_nn L.m0 _) τ1
  have fin : |(Λ 1 - 1 ^ 2 / 2 * Q) - (Λ 0 - 0 ^ 2 / 2 * Q)| ≤ E * |1 - 0| := by
    have d2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun τ => Λ τ - τ ^ 2 / 2 * Q) (∑ x, m x * (f' x * Mn lam m b J u a (gτ τ) x) - τ * Q) (Set.Icc 0 1) τ := fun τ _ => by
      have := (dΛ τ).sub ((((hasDerivAt_pow 2 τ)).div_const 2).mul_const Q)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le d2 (fun τ hτ => est τ hτ.1 hτ.2) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have e0 : Λ 1 - Λ 0 = log (avH l b K (fun x => m x * (H0 * u x)) fun φ => exp (ls (fun x => m x * f' x) φ)) := by
    have z0 : Λ 0 = log (ZH l b K fun x => m x * (H0 * u x)) := by simp only [hΛ, zero_smul, add_zero]
    have z1 : Λ 1 = log (ZH l b K ((fun x => m x * (H0 * u x)) + fun x => m x * f' x)) := by simp only [hΛ, one_smul]
    rw [z0, z1, ← log_div (ZH_pos H.hl _).ne' (ZH_pos H.hl _).ne', avH_exp]
  rw [← e0]
  clear_value E Q Λ
  rw [sub_zero, abs_one, mul_one] at fin
  have : Λ 1 - Λ 0 - Q / 2 = (Λ 1 - 1 ^ 2 / 2 * Q) - (Λ 0 - 0 ^ 2 / 2 * Q) := by ring
  rw [this]; exact fin

end Bs
end DSTriviality.Light1
