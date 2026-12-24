module

public import Mathlib

@[expose] public section

open Finset

namespace DSTriviality.Six

/-- `U₆` from the averages of the partial products. -/
def u6 {R : Type} [CommRing R] (e : Bool → Bool → Bool → Bool → Bool → Bool → R) : R :=
  e true true true true true true
  - (e true true false false false false * e false false true true true true + e true false true false false false * e false true false true true true
    + e true false false true false false * e false true true false true true + e false true true false false false * e true false false true true true
    + e false true false true false false * e true false true false true true + e false false true true false false * e true true false false true true
    + e false false false false true true * e true true true true false false
    + e true false false false true false * e false true true true false true + e false true false false true false * e true false true true false true
    + e false false true false true false * e true true false true false true + e false false false true true false * e true true true false false true
    + e true false false false false true * e false true true true true false + e false true false false false true * e true false true true true false
    + e false false true false false true * e true true false true true false + e false false false true false true * e true true true false true false)
  + 2 * (e false false false false true true * (e true true false false false false * e false false true true false false + e true false true false false false * e false true false true false false + e true false false true false false * e false true true false false false)
    + e true false false false true false * (e false true false false false true * e false false true true false false + e false false true false false true * e false true false true false false + e false false false true false true * e false true true false false false)
    + e false true false false true false * (e true false false false false true * e false false true true false false + e false false true false false true * e true false false true false false + e false false false true false true * e true false true false false false)
    + e false false true false true false * (e true false false false false true * e false true false true false false + e false true false false false true * e true false false true false false + e false false false true false true * e true true false false false false)
    + e false false false true true false * (e true false false false false true * e false true true false false false + e false true false false false true * e true false true false false false + e false false true false false true * e true true false false false false))

/-- Is the parity of the number of `true` odd? -/
def od (a b c d e f : Bool) : Bool := a ^^ b ^^ c ^^ d ^^ e ^^ f

/-- The sum over the colourings with three colours. -/
theorem comb {w : ℂ} (hw : 1 + w + w ^ 2 = 0) (e : Bool → Bool → Bool → Bool → Bool → Bool → ℂ) (h1 : e false false false false false false = 1)
    (h0 : ∀ a b c d x y, od a b c d x y = true → e a b c d x y = 0) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ x : Fin 3, ∑ y : Fin 3,
      w ^ (a : ℕ) * w ^ (b : ℕ) * w ^ (c : ℕ) * w ^ (d : ℕ) * w ^ (x : ℕ) * w ^ (y : ℕ) *
        ∏ k : Fin 3, e (decide (a = k)) (decide (b = k)) (decide (c = k)) (decide (d = k)) (decide (x = k)) (decide (y = k)) = 3 * u6 e := by
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  obtain ⟨v, hv⟩ : ∃ v, v = w ^ 2 := ⟨_, rfl⟩
  have m1 : w * w = v := by rw [hv]; ring
  have m2 : w * v = 1 := by rw [hv, ← h3]; ring
  have m3 : v * w = 1 := by rw [hv, ← h3]; ring
  have m4 : v * v = w := by rw [hv]; linear_combination w * h3
  have h2 : w ^ 2 = v := hv.symm
  have o : ∀ a b c d x y, e a b c d x y = if od a b c d x y = true then 0 else e a b c d x y := fun a b c d x y => by
    split_ifs with h
    · exact h0 _ _ _ _ _ _ h
    · rfl
  rw [show e = fun a b c d x y => if od a b c d x y = true then 0 else e a b c d x y from by ext a b c d x y; exact o a b c d x y]
  unfold u6
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, od, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, h2,
    decide_true, show decide ((0 : Fin 3) = 1) = false from rfl, show decide ((0 : Fin 3) = 2) = false from rfl, show decide ((1 : Fin 3) = 0) = false from rfl,
    show decide ((1 : Fin 3) = 2) = false from rfl, show decide ((2 : Fin 3) = 0) = false from rfl, show decide ((2 : Fin 3) = 1) = false from rfl,
    Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, h1, one_mul, mul_one, m1, m2, m3, m4]
  obtain rfl : v = -1 - w := by rw [hv]; linear_combination hw
  ring

end DSTriviality.Six
