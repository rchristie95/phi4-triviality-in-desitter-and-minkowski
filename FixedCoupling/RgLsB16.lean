import FixedCoupling.RgCrS4
import FixedCoupling.RgMom4
/-!
Package S4b (second half), part 16: the monomials as products of differences (`lsB_md`), and `F_C[V(Λ);V(Λ)]` as a finite sum of explicit terms (`lsB_FC`).
-/
open Finset MeasureTheory
open scoped NNReal
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace Rg
open sY_Idx

/-- The quadratic monomials as sums of at most four products `r D^a f D^b f`. -/
noncomputable def lsB_md : sY_Idx 4 → Fin 4 → ℝ × List (Fin 4 × Bool) × List (Fin 4 × Bool)
  | one => fun _ => (0, [], [])
  | four => fun _ => (0, [], [])
  | two => ![(1, [], []), (0, [], []), (0, [], []), (0, [], [])]
  | d1 μ => ![(1/2, [], [(μ, true)]), (-(1/2), [], [(μ, false)]), (0, [], []), (0, [], [])]
  | dd p => if p.1.1 = p.1.2 then ![(-1, [], [(p.1.1, false), (p.1.1, true)]), (0, [], []), (0, [], []), (0, [], [])] else
      ![(1/4, [], [(p.1.1, true), (p.1.2, true)]), (-(1/4), [], [(p.1.1, true), (p.1.2, false)]), (-(1/4), [], [(p.1.1, false), (p.1.2, true)]), (1/4, [], [(p.1.1, false), (p.1.2, false)])]
  | gg p => if p.1.1 = p.1.2 then ![(1/2, [(p.1.1, true)], [(p.1.1, true)]), (1/2, [(p.1.1, false)], [(p.1.1, false)]), (0, [], []), (0, [], [])] else
      ![(1/4, [(p.1.1, true)], [(p.1.2, true)]), (-(1/4), [(p.1.1, true)], [(p.1.2, false)]), (-(1/4), [(p.1.1, false)], [(p.1.2, true)]), (1/4, [(p.1.1, false)], [(p.1.2, false)])]

lemma lsB_md_bd (S : sY_Idx 4) (i : Fin 4) : |(lsB_md S i).1| ≤ 1 ∧ (lsB_md S i).2.1.length ≤ 2 ∧ (lsB_md S i).2.2.length ≤ 2 ∧
    (lsB_md S i).2.1.length + (lsB_md S i).2.2.length ≤ 2 ∧
    ((lsB_md S i).1 = 0 ∨ (S ≠ one ∧ S ≠ four ∧ (lsB_md S i).2.1.length + (lsB_md S i).2.2.length = sY_dif S)) := by
  have h4 : (4 : ℝ)⁻¹ ≤ 1 := by norm_num
  have h2 : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
  cases S with
  | dd p => by_cases h : p.1.1 = p.1.2 <;> fin_cases i <;> simp [lsB_md, h, sY_dif, h4, h2]
  | gg p => by_cases h : p.1.1 = p.1.2 <;> fin_cases i <;> simp [lsB_md, h, sY_dif, h4, h2]
  | _ => fin_cases i <;> simp [lsB_md, sY_dif, h4, h2]

section mon
variable {M : ℕ} [NeZero M]
lemma lsB_D1 (e : Fin 4 × Bool) (f : norm_Site 4 M → ℝ) (x) : mom_D [e] f x = f (x + Pi.single e.1 (if e.2 then 1 else -1)) - f x := rfl
lemma lsB_D2 (e e' : Fin 4 × Bool) (f : norm_Site 4 M → ℝ) (x) : mom_D [e, e'] f x = f (x + Pi.single e.1 (if e.2 then 1 else -1) + Pi.single e'.1 (if e'.2 then 1 else -1)) - f (x + Pi.single e.1 (if e.2 then 1 else -1))
    - (f (x + Pi.single e'.1 (if e'.2 then 1 else -1)) - f x) := rfl
lemma lsB_md_eq (S : sY_Idx 4) (h1 : S ≠ one) (h2 : S ≠ four) (f : norm_Site 4 M → ℝ) (x) :
    st_mon S f x = ∑ i, (lsB_md S i).1 * (mom_D (lsB_md S i).2.1 f x * mom_D (lsB_md S i).2.2 f x) := by
  have sg : ∀ (y : norm_Site 4 M) (μ : Fin 4), y + Pi.single μ (-1) = y - Pi.single μ 1 := fun y μ => by rw [Pi.single_neg, sub_eq_add_neg]
  rw [Fin.sum_univ_four]
  cases S with
  | one => exact absurd rfl h1
  | four => exact absurd rfl h2
  | two => simp [lsB_md, st_mon]; ring
  | d1 μ => simp [lsB_md, st_mon, lsB_D1, st_D, sg]; ring
  | dd p =>
    by_cases h : p.1.1 = p.1.2
    · simp [lsB_md, st_mon, h, lsB_D2, st_L, sg]; ring
    · simp [lsB_md, st_mon, h, lsB_D2, st_D, sg]
      have e : ∀ a b : norm_Site 4 M, x - a + b = x + b - a := fun a b => by abel
      ring
  | gg p =>
    by_cases h : p.1.1 = p.1.2
    · simp [lsB_md, st_mon, h, lsB_D1, sg]; ring
    · simp [lsB_md, st_mon, h, lsB_D1, st_D, sg]; ring
end mon

section forms
variable {L N : ℕ} [NeZero L]
/-- `φ ↦ D^lφ(x)`. -/
noncomputable def lsB_fl (l : List (Fin 4 × Bool)) (x : norm_Site 4 (L ^ N)) : crS_Lf L N :=
  Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap ((LinearMap.proj x).comp (mom_D l)))
lemma lsB_fl_ap (l) (x : norm_Site 4 (L ^ N)) (φ) : lsB_fl l x φ = (mom_D l φ x : ℂ) := rfl
lemma lsB_fl_c (C : st_Cov L N) (l l') (x y : norm_Site 4 (L ^ N)) : crS_c C (lsB_fl l x) (lsB_fl l' y) = (mom_DD C l l' x y : ℂ) := by
  rw [mom_DD_eq, crS_c]
  push_cast
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [lsB_fl_ap, lsB_fl_ap]; ring

variable {C : st_Cov L N} (hC : ∀ x y, C y x = C x y)
include hC
lemma lsB_DD_symm (l l') (x y : norm_Site 4 (L ^ N)) : mom_DD C l l' x y = mom_DD C l' l y x := by
  have := crS_c_symm C (lsB_fl l x) (lsB_fl l' y) hC
  rw [lsB_fl_c, lsB_fl_c] at this; exact_mod_cast this.symm
omit hC in
lemma lsB_FC_ex {ι : Type*} (s : Finset ι) (a : ℂ) (b : ι → ℂ) {A F : st_Fn L N} {G : ι → st_Fn L N} (hA : mom_pol 5 A) (hF : mom_pol 5 F) (hG : ∀ i, mom_pol 5 (G i)) (φ) :
    st_FC C A (a • F + ∑ i ∈ s, b i • G i) φ = a * st_FC C A F φ + ∑ i ∈ s, b i * st_FC C A (G i) φ := by
  have h1 := crS_FC_l2 C a 1 hA hF (stA_pol_sum s fun i _ => stA_pol_smul (hG i) (b i))
  rw [one_smul, one_smul, crS_FC_sum C hA s _ fun i => stA_pol_smul (hG i) (b i)] at h1
  rw [h1]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h2 := crS_FC_l2 C (b i) 0 hA (hG i) (hG i)
  rw [zero_smul, add_zero, zero_smul, add_zero] at h2
  rw [h2]; rfl

/-- `∑_x U₄ φ⁴ + ∑ q_τ D^aφ D^bφ`, one site. -/
noncomputable def lsB_Vs {ι : Type*} [Fintype ι] (U4 : ℝ) (q : ι → ℝ) (a b : ι → List (Fin 4 × Bool)) (x : norm_Site 4 (L ^ N)) : st_Fn L N :=
  (U4 : ℂ) • crS_P4 (lsB_fl [] x) + ∑ τ, (q τ : ℂ) • crS_P2 (lsB_fl (a τ) x) (lsB_fl (b τ) x)
omit hC in
lemma lsB_Vs_pol {ι : Type*} [Fintype ι] (U4 : ℝ) (q : ι → ℝ) (a b : ι → List (Fin 4 × Bool)) (x : norm_Site 4 (L ^ N)) : mom_pol 5 (lsB_Vs U4 q a b x : st_Fn L N) :=
  stA_pol_add (stA_pol_smul (crS_P4_pol _) _) (stA_pol_sum _ fun _ _ => stA_pol_smul (crS_P2_pol5 _ _) _)

theorem lsB_Fxy {ι : Type*} [Fintype ι] (U4 : norm_Site 4 (L ^ N) → ℝ) (q : ι → norm_Site 4 (L ^ N) → ℝ) (a b : ι → List (Fin 4 × Bool)) (x y : norm_Site 4 (L ^ N)) (φ) :
    let c := fun l l' => mom_DD C l l' x y
    let u := fun l => mom_D l φ x
    let v := fun l => mom_D l φ y
    st_FC C (lsB_Vs (U4 x) (fun τ => q τ x) a b x) (lsB_Vs (U4 y) (fun τ => q τ y) a b y) φ = ((
      U4 x * U4 y * (16 * c [] [] * u [] ^ 3 * v [] ^ 3 + 72 * c [] [] ^ 2 * u [] ^ 2 * v [] ^ 2 + 96 * c [] [] ^ 3 * u [] * v [] + 24 * c [] [] ^ 4) +
      ∑ τ, U4 x * q τ y * (4 * u [] ^ 3 * (c [] (a τ) * v (b τ) + c [] (b τ) * v (a τ)) + 12 * c [] (a τ) * c [] (b τ) * u [] ^ 2) +
      ∑ τ, q τ x * (U4 y * (4 * v [] ^ 3 * (c (a τ) [] * u (b τ) + c (b τ) [] * u (a τ)) + 12 * c (a τ) [] * c (b τ) [] * v [] ^ 2) +
        ∑ τ', q τ' y * (c (a τ) (a τ') * u (b τ) * v (b τ') + c (a τ) (b τ') * u (b τ) * v (a τ') + c (b τ) (a τ') * u (a τ) * v (b τ') + c (b τ) (b τ') * u (a τ) * v (a τ') +
          (c (a τ) (a τ') * c (b τ) (b τ') + c (a τ) (b τ') * c (b τ) (a τ')))) : ℝ) : ℂ) := by
  intro c u v
  have pV := lsB_Vs_pol (U4 y) (fun τ => q τ y) a b y
  have e1 : ∀ F : st_Fn L N, mom_pol 5 F → st_FC C F (lsB_Vs (U4 y) (fun τ => q τ y) a b y) φ =
      U4 y * st_FC C F (crS_P4 (lsB_fl [] y)) φ + ∑ τ, q τ y * st_FC C F (crS_P2 (lsB_fl (a τ) y) (lsB_fl (b τ) y)) φ := fun F hF =>
    lsB_FC_ex univ (U4 y : ℂ) (fun τ => (q τ y : ℂ)) hF (crS_P4_pol _) (fun τ => crS_P2_pol5 _ _) φ
  have e2 := lsB_FC_ex (C := C) univ (U4 x : ℂ) (fun τ => (q τ x : ℂ)) pV (crS_P4_pol (lsB_fl [] x)) (fun τ => crS_P2_pol5 (lsB_fl (a τ) x) (lsB_fl (b τ) x)) φ
  rw [stA_FC_comm]
  refine e2.trans ?_
  simp only [stA_FC_comm C (lsB_Vs (U4 y) (fun τ => q τ y) a b y)]
  rw [e1 _ (crS_P4_pol _)]
  simp only [e1 _ (crS_P2_pol5 _ _), stA_FC_comm C (crS_P2 _ _) (crS_P4 _), crS_F44 hC, crS_F42 hC, crS_F22 hC, lsB_fl_ap, lsB_fl_c, lsB_DD_symm hC [] _ y x]
  push_cast
  simp only [mul_add, mul_sum, sum_add_distrib]
  simp only [c, u, v]
  ring_nf
end forms
end Rg
