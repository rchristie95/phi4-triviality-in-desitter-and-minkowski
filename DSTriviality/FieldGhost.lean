module

public import DSTriviality.FieldIneq
public import DSTriviality.GhsMono

/-!
# The curvature of the magnetization, for Ising spins in a field

`ghost`: expectations in a field are correlations with one more spin.  `ising_field`: the inequality `field_ineq` for Ising spins on a finite set with couplings `K₀`
and the field `H`, in terms of the means and cumulants of the state `st (ising 1) K₀ H`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Current

open _root_.DSTriviality.Src
open Spin (ising ising_law Tm)
open PhiFour (nsq pair)

set_option linter.unusedSectionVars false

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The couplings with the spin `none` for the field. -/
def gk (K₀ : Sym2 S → ℝ≥0) (H : S → ℝ≥0) : Sym2 (Option S) → ℝ≥0 :=
  Sym2.lift ⟨fun a b => match a, b with
    | some a, some b => K₀ s(a, b)
    | some a, none => H a
    | none, some b => H b
    | none, none => 0, fun a b => by
      cases a <;> cases b <;> simp only [Sym2.eq_swap]⟩

variable (K₀ : Sym2 S → ℝ≥0) (H : S → ℝ≥0)

@[simp] lemma gk_ss (a b : S) : gk K₀ H s(some a, some b) = K₀ s(a, b) := rfl
@[simp] lemma gk_sn (a : S) : gk K₀ H s(some a, none) = H a := rfl
@[simp] lemma gk_ns (a : S) : gk K₀ H s(none, some a) = H a := rfl
@[simp] lemma gk_nn : gk K₀ H s(none, none) = 0 := rfl

/-- The couplings as a matrix. -/
def mt : Matrix S S ℝ := fun a b => K₀ s(a, b)

/-- The state in the field. -/
noncomputable def stI : Measure (S → ℝ) := st (ising 1) (mt K₀) fun a => (H a : ℝ)

lemma sum_opt (F : (S → ZMod 2) → ℝ) : ∑ s : Option S → ZMod 2, F (fun x => s none + s (some x)) = 2 * ∑ s, F s := by
  have two2 : ∀ a b : ZMod 2, a + (a + b) = b := by decide
  let e : (Option S → ZMod 2) ≃ ZMod 2 × (S → ZMod 2) :=
    { toFun := fun s => (s none, fun x => s none + s (some x))
      invFun := fun p o => o.elim p.1 fun x => p.1 + p.2 x
      left_inv := fun s => by ext o; cases o <;> simp [two2]
      right_inv := fun p => by ext <;> simp [two2] }
  refine (Fintype.sum_equiv e _ (fun p => F p.2) fun s => rfl).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  push_cast; ring

variable {K₀ H}

lemma pair_opt (s : Option S → ZMod 2) : pair (fun x y => (gk K₀ H s(x, y) : ℝ)) (fun x => sg (s x))
    = pair (mt K₀) (fun x => sg (s none + s (some x))) + lin (fun a => (H a : ℝ)) fun x => sg (s none + s (some x)) := by
  have sq : ∀ a : ZMod 2, sg a * sg a = 1 := fun a => by unfold sg; split_ifs <;> norm_num
  unfold pair lin mt
  simp only [Fintype.sum_option, gk_ss, gk_sn, gk_ns, gk_nn, NNReal.coe_zero, zero_mul, zero_add, sg_add, sum_add_distrib]
  have e : ∀ x y, (K₀ s(x, y) : ℝ) * (sg (s none) * sg (s (some x))) * (sg (s none) * sg (s (some y))) = K₀ s(x, y) * sg (s (some x)) * sg (s (some y)) := fun x y => by
    linear_combination (K₀ s(x, y) * sg (s (some x)) * sg (s (some y)) : ℝ) * sq (s none)
  simp only [e]
  have e1 : ∑ x, (H x : ℝ) * sg (s none) * sg (s (some x)) = ∑ x, (H x : ℝ) * (sg (s none) * sg (s (some x))) := sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, (H x : ℝ) * sg (s (some x)) * sg (s none) = ∑ x, (H x : ℝ) * (sg (s none) * sg (s (some x))) := sum_congr rfl fun x _ => by ring
  rw [e1, e2]; ring

/-- **A field is one more spin.** -/
theorem ghost (hK : ∀ a, K₀ s(a, a) = 0) (A : Option S → ZMod 2) {f : (S → ℝ) → ℝ} (hf : Measurable f)
    (hA : ∀ s : Option S → ZMod 2, chi A s = f fun x => sg (s none + s (some x))) : rc (gk K₀ H) A = ∫ φ, f φ ∂stI K₀ H := by
  have dg : ∀ x, gk K₀ H s(x, x) = 0 := fun x => by cases x <;> simp [hK]
  have num : ∀ (A : Option S → ZMod 2) (f : (S → ℝ) → ℝ), Measurable f → (∀ s : Option S → ZMod 2, chi A s = f fun x => sg (s none + s (some x))) →
      Ir (fun e => (gk K₀ H e : ℝ)) A = 2 * ∫ φ, f φ * Real.exp (pair (mt K₀) φ + lin (fun a => (H a : ℝ)) φ) ∂Spin.free S (ising 1) := fun A f hf hA => by
    rw [free_ising (f := fun φ => f φ * Real.exp (pair (mt K₀) φ + lin (fun a => (H a : ℝ)) φ)) (hf.mul ((PhiFour.measurable_pair _).add (lin_meas _)).exp),
      ← sum_opt fun s => f (fun x => sg (s x)) * Real.exp (pair (mt K₀) (fun x => sg (s x)) + lin (fun a => (H a : ℝ)) fun x => sg (s x))]
    unfold Ir
    refine sum_congr rfl fun s _ => ?_
    rw [hA, Real.exp_sum, ← pair_edges _ dg, pair_opt]
  rw [rc_Ir, num A f hf hA, num 0 (fun _ => 1) measurable_const fun s => by simp [chi, sg], stI, st_val, mul_div_mul_left _ _ two_ne_zero]
  simp only [one_mul]

/-! ### The terms of the inequality -/

section terms
variable (hK : ∀ a, K₀ s(a, a) = 0)
include hK

lemma gh1 (a : S) : rc (gk K₀ H) (dl (some a) + dl none) = mn (stI K₀ H) a :=
  ghost hK _ (f := fun φ => φ a) (by fun_prop) fun s => by simp only [chi_add, chi_dl, sg_add]; ring

lemma sg_sq (a : ZMod 2) : sg a * sg a = 1 := by unfold sg; split_ifs <;> norm_num

lemma gh2 (a b : S) : rc (gk K₀ H) (dl (some a) + dl (some b)) = ∫ φ, φ a * φ b ∂stI K₀ H :=
  ghost hK _ (f := fun φ => φ a * φ b) (by fun_prop) fun s => by
    simp only [chi_add, chi_dl, sg_add]; linear_combination -(sg (s (some a)) * sg (s (some b))) * sg_sq hK (s none)

lemma gh3 (y u v : S) : rc (gk K₀ H) (dl (some y) + dl none + (dl (some u) + dl (some v))) = ∫ φ, φ y * (φ u * φ v) ∂stI K₀ H :=
  ghost hK _ (f := fun φ => φ y * (φ u * φ v)) (by fun_prop) fun s => by
    simp only [chi_add, chi_dl, sg_add]; linear_combination -(sg (s none) * sg (s (some y)) * sg (s (some u)) * sg (s (some v))) * sg_sq hK (s none)

/-- `⟨φ_y; φ_u φ_v⟩`. -/
noncomputable def ct (ν : Measure (S → ℝ)) (y u v : S) : ℝ := ∫ φ, φ y * (φ u * φ v) ∂ν - (∫ φ, φ y ∂ν) * ∫ φ, φ u * φ v ∂ν

lemma gh_c2 (y u v : S) : c2 (fun e => (gk K₀ H e : ℝ)) (dl (some y) + dl none) (dl (some u) + dl (some v)) = ct (stI K₀ H) y u v := by
  unfold c2 ct; rw [co_rc, co_rc, co_rc, gh3 hK, gh1 hK, gh2 hK]; rfl

lemma gh_c3 (x y z : S) : c3 (fun e => (gk K₀ H e : ℝ)) (dl (some x) + dl none) (dl (some y) + dl none) (dl (some z) + dl none) = k3 (stI K₀ H) x y z := by
  unfold c3 k3
  simp only [co_rc]
  rw [show (dl (some x) + dl none + (dl (some y) + dl none) + (dl (some z) + dl none) : Option S → ZMod 2) = dl (some x) + dl none + (dl (some y) + dl (some z)) by
    rw [add_assoc, dl_gg], dl_gg, dl_gg, dl_gg, gh1 hK, gh1 hK, gh1 hK, gh2 hK, gh2 hK, gh2 hK, gh3 hK]
  rfl

lemma gh_rt (a b : S) : rt (gk K₀ H) none (some a) (some b) = cv (stI K₀ H) a b := by
  rw [rt_eq, gh2 hK, gh1 hK, gh1 hK]; rfl

lemma gh_rz (a b : S) : rz (gk K₀ H) none (dl (some a) + dl (some b)) = Spin.G (ising 1) (mt K₀) a b := by
  have e : Kof (gk K₀ H) (touch {none}) = gk K₀ 0 := by
    ext e
    induction e using Sym2.ind with
    | _ x y => cases x <;> cases y <;> simp [Kof, mem_touch]
  unfold rz G0
  rw [cT_Kof, e]
  refine (gh2 (H := 0) hK a b).trans ?_
  rw [stI, st_val]
  simp only [Pi.zero_apply, NNReal.coe_zero, lin, zero_mul, sum_const_zero, add_zero]
  rfl

end terms

variable (K₀ H) in
/-- **The inequality for Ising spins in a field.** -/
theorem ising_field (hK : ∀ a, K₀ s(a, a) = 0) {L : S → S → ℝ≥0} (hL : ∀ e, (∑ u, ∑ v, if e = s(u, v) then L u v else 0) ≤ K₀ e) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) :
    let ν := stI K₀ H
    let G := Spin.G (ising 1) (mt K₀)
    let X : S → ℝ := fun u => ∑ x, (H x : ℝ) * G x u
    ∑ o, ∑ x, ∑ y, (H o : ℝ) * H x * H y * k3 ν o x y + 2 * δ * ∑ u, ∑ v, (L u v : ℝ) * (∑ y, (H y : ℝ) * ct ν y u v) * (∑ x, (H x : ℝ) * cv ν x u) ^ 2
      ≤ 2 * δ ^ 2 * ∑ u, ∑ v, ∑ k, ∑ l, (L u v : ℝ) * L k l * (4 * (mn ν u * mn ν l * G v k + mn ν u * mn ν k * G v l + mn ν v * mn ν l * G u k + mn ν v * mn ν k * G u l))
        * (G u k * X u * X k) := by
  intro ν G X
  set L' : Option S → Option S → ℝ≥0 := fun a b => match a, b with
    | some a, some b => L a b
    | _, _ => 0 with hL'
  have l1 : ∀ a b, L' (some a) (some b) = L a b := fun a b => rfl
  have l2 : ∀ a, L' a none = 0 := fun a => by cases a <;> rfl
  have l3 : ∀ a, L' none a = 0 := fun a => rfl
  have key := field_ineq (K := gk K₀ H) (g := none) (L := L') (fun e => by
    simp only [Fintype.sum_option, l1, l2, l3, ite_self, sum_const_zero, zero_add]
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | none => simp
      | some x =>
        cases y with
        | none => simp
        | some y =>
          have := hL s(x, y)
          simpa using this) (fun u v h => by
      cases u with
      | none => exact absurd (l3 v) h
      | some u => cases v with
        | none => exact absurd (l2 (some u)) h
        | some v => simp) δ0 δ1
  have eX : ∀ u : S, Xz (gk K₀ H) none (some u) = X u := fun u => by
    unfold Xz
    simp only [Fintype.sum_option, gk_nn, gk_sn, NNReal.coe_zero, zero_mul, zero_add, gh_rz hK]
    rfl
  have ec : ∀ u : S, chh (gk K₀ H) none (some u) = ∑ x, (H x : ℝ) * cv ν x u := fun u => by
    unfold chh
    simp only [Fintype.sum_option, gk_nn, gk_sn, NNReal.coe_zero, zero_mul, zero_add, gh_rt hK]
    rfl
  have eD : ∀ u v : S, Df (gk K₀ H) none (some u) (some v) = ∑ y, (H y : ℝ) * ct ν y u v := fun u v => by
    unfold Df
    simp only [Fintype.sum_option, gk_nn, gk_sn, NNReal.coe_zero, zero_mul, zero_add, gh_c2 hK]
    rfl
  have eE : ∀ u v k l : S, Ef (gk K₀ H) none (some u) (some v) (some k) (some l)
      = 4 * (mn ν u * mn ν l * G v k + mn ν u * mn ν k * G v l + mn ν v * mn ν l * G u k + mn ν v * mn ν k * G u l) := fun u v k l => by
    unfold Ef; simp only [gh1 hK, gh_rz hK]; rfl
  simp only [Fintype.sum_option, gk_nn, gk_sn, l1, l2, l3, NNReal.coe_zero, zero_mul, mul_zero, sum_const_zero, zero_add, gh_c3 hK, eX, ec, eD, eE, gh_rz hK] at key
  exact key

end DSTriviality.Current
