import FixedCoupling.RgCrS3
/-!
# Second-order map, part 4: `F_C[V_x; V(Λ)]` for a potential of the symmetric class

`crS_V a4 a2 b u`: coefficients `a4` of `φ⁴`, `a2` of `φ²`, `b` of every `φ Δ_μ φ`, constant part `u(x)`.
`crS_A a2 b f = a2 f + b Δ f`. The covariance is `C(x,y) = f(y - x)` with `f` even; `g = A f`, `h = A g`.
* `crS_FV`: smoothness, the fourth derivative on constants (`st_flq 4`) and the second derivative at zero as sums over `z = y - x`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSimpArgs false
namespace Rg
open sY_Idx
section four
variable {L N : ℕ}
/-- `a2 f + b Δ f`. -/
noncomputable def crS_A (a2 b : ℝ) (f : norm_Site 4 (L ^ N) → ℝ) (y : norm_Site 4 (L ^ N)) : ℝ :=
  a2 * f y + b * ∑ μ : Fin 4, (f (y + Pi.single μ 1) + f (y - Pi.single μ 1) - 2 * f y)
lemma crS_A_shift (a2 b : ℝ) (f : norm_Site 4 (L ^ N) → ℝ) (x y) : crS_A a2 b (fun y => f (y - x)) y = crS_A a2 b f (y - x) := by
  simp only [crS_A]
  congr 2; refine sum_congr rfl fun μ _ => ?_
  rw [show y + Pi.single μ 1 - x = y - x + Pi.single μ 1 by abel, show y - Pi.single μ 1 - x = y - x - Pi.single μ 1 by abel]
lemma crS_A_even (a2 b : ℝ) {f : norm_Site 4 (L ^ N) → ℝ} (hf : ∀ z, f (-z) = f z) (z) : crS_A a2 b f (-z) = crS_A a2 b f z := by
  simp only [crS_A, hf]
  congr 2; refine sum_congr rfl fun μ _ => ?_
  rw [show -z + Pi.single μ 1 = -(z - Pi.single μ 1) by abel, show -z - Pi.single μ 1 = -(z + Pi.single μ 1) by abel, hf, hf]; ring
/-- A potential of the symmetric class. -/
noncomputable def crS_V (a4 a2 b : ℝ) (u : norm_Site 4 (L ^ N) → ℂ) : st_Pot L N := fun x S => match S with
  | one => u x | four => (a4 : ℂ) | two => (a2 : ℂ)
  | dd p => if p.1.1 = p.1.2 then (b : ℂ) else 0
  | _ => 0
lemma crS_sum_pr {M : Type*} [AddCommMonoid M] (g : Fin 4 → M) : ∑ p : sY_Pr 4, (if p.1.1 = p.1.2 then g p.1.1 else 0) = ∑ μ, g μ := by
  symm
  refine Fintype.sum_of_injective (fun μ : Fin 4 => (⟨(μ, μ), le_rfl⟩ : sY_Pr 4)) (fun a b h => ?_) _ _ (fun p hp => ?_) (fun μ => ?_)
  · have := congrArg (fun p : sY_Pr 4 => p.1.1) h; exact this
  · refine ite_eq_right fun h => hp ⟨p.1.1, ?_⟩
    exact Subtype.ext (Prod.ext rfl h)
  · simp
variable [NeZero L]
/-- `a2 φ_x + b (Δφ)_x`. -/
noncomputable def crS_m (a2 b : ℝ) (x : norm_Site 4 (L ^ N)) : crS_Lf L N :=
  a2 • stA_ev x + b • ∑ μ : Fin 4, (stA_ev (x + Pi.single μ 1) + stA_ev (x - Pi.single μ 1) - (2 : ℝ) • stA_ev x)
lemma crS_m_ap (a2 b : ℝ) (x) (v : st_Fld L N) : crS_m a2 b x v = (crS_A a2 b v x : ℝ) := by
  simp only [crS_m, crS_A, _root_.add_apply, _root_.smul_apply, _root_.sum_apply, _root_.sub_apply, stA_ev_apply, Complex.real_smul]
  push_cast; rfl
lemma crS_lf_sum (l : crS_Lf L N) (v : st_Fld L N) : l v = ∑ y, (v y : ℂ) * l (Pi.single y 1) := by
  have : v = ∑ y, v y • (Pi.single y 1 : st_Fld L N) := by ext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  rw [map_sum]; exact sum_congr rfl fun y _ => by rw [map_smul, Complex.real_smul]
lemma crS_c_re (C : st_Cov L N) (l k : crS_Lf L N) (r : norm_Site 4 (L ^ N) → ℝ) (hr : ∀ a, k (C a) = (r a : ℂ)) : crS_c C l k = l r := by
  rw [crS_lf_sum l r, crS_c]
  refine sum_congr rfl fun a _ => ?_
  rw [← hr a, crS_lf_sum k (C a), sum_mul]
  exact sum_congr rfl fun b _ => by ring
lemma crS_Vx (a4 a2 b : ℝ) (u) (x : norm_Site 4 (L ^ N)) : st_Vx (crS_V a4 a2 b u) x =
    u x • (fun _ => 1 : st_Fn L N) + (1 : ℂ) • ((a4 : ℂ) • crS_P4 (stA_ev x) + (1 : ℂ) • crS_P2 (stA_ev x) (crS_m a2 b x)) := by
  funext φ
  rw [st_Vx, sY_sum_idx]
  have e : ∑ p : sY_Pr 4, crS_V a4 a2 b u x (dd p) * (st_mon (dd p) φ x : ℂ) = ∑ μ : Fin 4, (b : ℂ) * (φ x * (st_L μ φ x : ℝ)) := by
    rw [← crS_sum_pr fun μ => (b : ℂ) * (φ x * (st_L μ φ x : ℝ))]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p.1.1 = p.1.2
    · simp only [crS_V, st_mon, h, ite_true]; push_cast; rfl
    · simp only [crS_V, h, ite_false, zero_mul]
  rw [e]
  simp only [crS_V, st_mon, zero_mul, sum_const_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, crS_P4, crS_P2, stA_ev_apply, crS_m_ap, crS_A, st_L]
  push_cast
  simp only [mul_add, mul_sum]
  have : ∀ s t w : ℂ, s + t = w → s + t = w := fun _ _ _ h => h
  rw [show ∀ s : ℂ, u x * 1 + (a2 : ℂ) * (φ x : ℂ) ^ 2 + (a4 : ℂ) * (φ x : ℂ) ^ 4 + s = u x * 1 + (1 * ((a4 : ℂ) * (φ x : ℂ) ^ 4) + ((1 : ℂ) * (1 * ((φ x : ℂ) * ((a2 : ℂ) * φ x))) + s)) from fun s => by ring]
  congr 3
  exact sum_congr rfl fun μ _ => by ring
lemma crS_FC_one {C : st_Cov L N} (hC : ∀ x y, C y x = C x y) (A : st_Fn L N) (hA : mom_pol 5 A) : st_FC C (fun _ => 1) A = 0 := by
  have e : st_heat (-(1 / 2)) C (fun _ => 1 : st_Fn L N) = 1 := by
    funext φ
    have h := crS_heat (stA_ev 0) (stA_ev 0) hC (-(1 / 2)) 1 (by norm_num) 0 0 (by norm_num) φ
    rw [show crS_M (stA_ev (0 : norm_Site 4 (L ^ N))) (stA_ev 0) 0 0 = fun _ => 1 by funext φ; simp [crS_M_ap]] at h
    rw [h]; simp [crS_R]
  rw [st_FC, e, one_mul, stA_heat_inv _ _ (stA_pol_mono (by omega) hA)]
  funext φ; simp
lemma crS_FC_sum (C : st_Cov L N) {A : st_Fn L N} (hA : mom_pol 5 A) {ι : Type*} (s : Finset ι) (F : ι → st_Fn L N) (hF : ∀ i, mom_pol 5 (F i)) :
    st_FC C A (∑ i ∈ s, F i) = ∑ i ∈ s, st_FC C A (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using crS_FC_z C A hA
  | insert i s hi ih =>
    have := crS_FC_l2 C 1 1 hA (hF i) (stA_pol_sum s fun i _ => hF i)
    simp only [one_smul] at this
    rw [sum_insert hi, sum_insert hi, this, ih]
end four

section five
variable {L N : ℕ} [NeZero L]
/-- The summand of the second derivative of `F_C[V_x;V(Λ)]` at zero; `z = y - x`, `y = x + z`. -/
noncomputable def crS_be (f : norm_Site 4 (L ^ N) → ℝ) (a4 a2 b : ℝ) (x : norm_Site 4 (L ^ N)) (v w : st_Fld L N) (z : norm_Site 4 (L ^ N)) : ℝ :=
  let A := crS_A (L := L) (N := N) a2 b
  let y := x + z
  96 * a4 ^ 2 * f z ^ 3 * (v x * w y + w x * v y) + 24 * a4 * f z * A f z * (v x * w x) + 24 * a4 * f z * A f z * (v y * w y) +
    (f z * (A v x * A w y + A w x * A v y) + A f z * (A v x * w y + A w x * v y) + A f z * (v x * A w y + w x * A v y) + A (A f) z * (v x * w y + w x * v y))
variable {C : st_Cov L N} {f : norm_Site 4 (L ^ N) → ℝ} (hCf : ∀ x y, C x y = f (y - x)) (hf : ∀ z, f (-z) = f z)
include hCf hf
theorem crS_FVxy (a4 a2 b : ℝ) (u) (x y : norm_Site 4 (L ^ N)) :
    let F := st_FC C (st_Vx (crS_V a4 a2 b u) x) (st_Vx (crS_V a4 a2 b u) y)
    ContDiff ℝ ∞ F ∧ st_flq 4 F = ((72 * a4 ^ 2 * f (y - x) ^ 2 + 8 * a4 * (a2 * f (y - x) + crS_A a2 b f (y - x)) : ℝ) : ℂ) ∧
      ∀ v w, stA_B F v w = (crS_be f a4 a2 b x v w (y - x) : ℝ) := by
  intro F
  have hC : ∀ x y, C y x = C x y := fun x y => by rw [hCf, hCf, ← hf, neg_sub]
  have hg := crS_A_even a2 b hf
  have cx : ∀ a, C a = fun y => f (y - a) := fun a => funext fun y => hCf a y
  have c1 : ∀ a k, crS_c C k (stA_ev a) = k fun d => f (d - a) := fun a k => crS_c_re C _ _ _ fun d => by rw [stA_ev_apply, hCf, ← hf, neg_sub]
  have c2 : ∀ a k, crS_c C k (crS_m a2 b a) = k fun d => crS_A a2 b f (d - a) := fun a k =>
    crS_c_re C _ _ _ fun d => by rw [crS_m_ap, cx, crS_A_shift, ← hg, neg_sub]
  have d1 : ∀ x y, crS_c C (stA_ev x) (stA_ev y) = (f (y - x) : ℂ) := fun x y => by rw [c1, stA_ev_apply, ← hf, neg_sub]
  have d2 : ∀ x y, crS_c C (stA_ev x) (crS_m a2 b y) = (crS_A a2 b f (y - x) : ℂ) := fun x y => by rw [c2, stA_ev_apply, ← hg, neg_sub]
  have d3 : crS_c C (crS_m a2 b x) (stA_ev y) = (crS_A a2 b f (y - x) : ℂ) := by rw [c1, crS_m_ap, crS_A_shift, ← hg, neg_sub]
  have d4 : crS_c C (crS_m a2 b x) (crS_m a2 b y) = (crS_A a2 b (crS_A a2 b f) (y - x) : ℂ) := by
    rw [c2, crS_m_ap, crS_A_shift, ← crS_A_even a2 b hg, neg_sub]
  have m1 : ∀ x, crS_m a2 b x (1 : st_Fld L N) = (a2 : ℂ) := fun x => by rw [crS_m_ap]; simp [crS_A]; right; norm_num
  have e1 : ∀ x : norm_Site 4 (L ^ N), stA_ev x (1 : st_Fld L N) = (1 : ℂ) := fun x => by simp
  obtain ⟨p1, q1, r1⟩ := crS_v44 hC (stA_ev x) (stA_ev y)
  obtain ⟨p2, q2, r2⟩ := crS_v42 hC (stA_ev x) (stA_ev y) (crS_m a2 b y)
  obtain ⟨p3, q3, r3⟩ := crS_v42 hC (stA_ev y) (stA_ev x) (crS_m a2 b x)
  obtain ⟨p4, q4, r4⟩ := crS_v22 hC (stA_ev x) (crS_m a2 b x) (stA_ev y) (crS_m a2 b y)
  have P4 := fun x : norm_Site 4 (L ^ N) => crS_P4_pol (stA_ev x : crS_Lf L N)
  have P2 := fun x : norm_Site 4 (L ^ N) => crS_P2_pol5 (stA_ev x : crS_Lf L N) (crS_m a2 b x)
  have PW := fun x : norm_Site 4 (L ^ N) => stA_pol_add (stA_pol_smul (P4 x) (a4 : ℂ)) (stA_pol_smul (P2 x) (1 : ℂ))
  have p0 : mom_pol 5 (fun _ => 1 : st_Fn L N) := stA_pol_mono (by omega) (stA_pol_const (1 : ℂ))
  have e : F = ((a4 : ℂ) * a4) • st_FC C (crS_P4 (stA_ev x)) (crS_P4 (stA_ev y)) + ((a4 : ℂ) • st_FC C (crS_P4 (stA_ev x)) (crS_P2 (stA_ev y) (crS_m a2 b y)) +
      ((a4 : ℂ) • st_FC C (crS_P4 (stA_ev y)) (crS_P2 (stA_ev x) (crS_m a2 b x)) + st_FC C (crS_P2 (stA_ev x) (crS_m a2 b x)) (crS_P2 (stA_ev y) (crS_m a2 b y)))) := by
    simp only [F]
    rw [crS_Vx, crS_Vx, crS_FC_l1 C _ _ (stA_pol_add (stA_pol_smul p0 _) (stA_pol_smul (PW y) _)) p0 (PW x),
      crS_FC_one hC _ (stA_pol_add (stA_pol_smul p0 _) (stA_pol_smul (PW y) _)), crS_FC_l2 C _ _ (PW x) p0 (PW y), stA_FC_comm C _ (fun _ => 1),
      crS_FC_one hC _ (PW x), crS_FC_l1 C _ _ (PW y) (P4 x) (P2 x), crS_FC_l2 C _ _ (P4 x) (P4 y) (P2 y), crS_FC_l2 C _ _ (P2 x) (P4 y) (P2 y),
      stA_FC_comm C (crS_P2 _ _) (crS_P4 _)]
    module
  have s1 := stA_sma (st_fl_smul_sm (a4 : ℂ) p3) p4
  have s2 := stA_sma (st_fl_smul_sm (a4 : ℂ) p2) s1
  have hfs : f (x - y) = f (y - x) := by rw [← hf, neg_sub]
  have hgs : crS_A a2 b f (x - y) = crS_A a2 b f (y - x) := by rw [← hg, neg_sub]
  rw [e]
  refine ⟨stA_sma (st_fl_smul_sm _ p1) s2, ?_, fun v w => ?_⟩
  · rw [st_flq_lin 4 _ p1 s2, st_flq_lin 4 _ p2 s1, st_flq_lin 4 _ p3 p4, q1, q2, q3, q4]
    simp only [d1, d2, m1, e1, hfs, hgs]; push_cast; ring
  · rw [crS_B_lin _ p1 s2, crS_B_lin _ p2 s1, crS_B_lin _ p3 p4, r1, r2, r3, r4]
    simp only [d1, d2, d3, d4, hfs, hgs, crS_m_ap, stA_ev_apply, crS_be, add_sub_cancel]; push_cast; ring
/-- `F_C[V_x; V(Λ)]`: the two functionals as sums over `z = y - x`. -/
theorem crS_FV (a4 a2 b : ℝ) (u) (x : norm_Site 4 (L ^ N)) :
    let F := st_FC C (st_Vx (crS_V a4 a2 b u) x) (st_VX (crS_V a4 a2 b u) univ)
    st_flq 4 F = ((∑ z, (72 * a4 ^ 2 * f z ^ 2 + 8 * a4 * (a2 * f z + crS_A a2 b f z)) : ℝ) : ℂ) ∧
      ∀ v w, stA_B F v w = ((∑ z, crS_be f a4 a2 b x v w z : ℝ) : ℂ) := by
  intro F
  have h := fun y => crS_FVxy hCf hf a4 a2 b u x y
  have e : F = ∑ y, (1 : ℂ) • st_FC C (st_Vx (crS_V a4 a2 b u) x) (st_Vx (crS_V a4 a2 b u) y) := by
    simp only [F, st_VX, one_smul]; exact crS_FC_sum C (stA_Vx_pol _ x) _ _ fun y => stA_Vx_pol _ y
  rw [e]
  refine ⟨?_, fun v w => ?_⟩
  · rw [st_fl_lin_comb _ (fun a _ _ => st_flq_lin 4 a) _ _ _ fun y => (h y).1, Complex.ofReal_sum]
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => by rw [one_mul, (h y).2.1]; rfl
  · rw [st_fl_lin_comb (fun F => stA_B F v w) (fun a _ _ h1 h2 => crS_B_lin a h1 h2 v w) _ _ _ fun y => (h y).1, Complex.ofReal_sum]
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => by rw [one_mul, (h y).2.2]; rfl
end five
end Rg
