import FixedCoupling.RgCon3
import FixedCoupling.RgNorm4

/-!
From the lattice `ℤ^d` to the torus `(ℤ/M)^d`, for **Proposition 8 (T2)** of `notes/t2_t4_norms.md`.

* `con_pi` is the projection, `con_lift` the periodic lift of a function on the torus.
* `con_Nm_iff`: the norm `norm_Phi` of `RgNorm4` on the torus is the norm of `RgSY9` of the lift.
* `con_ext`: a function with bounds near `z` (`con_Lc`) agrees at distance `≤ C₀ R` of `z` with a function
  on the torus, with a norm at most `B` times larger. This is where `M ≥ (2 C₀ + 10) R` is used: the region
  does not wind around the torus, and there is room for the cutoff. (In the text `L^N ≥ L² R`, `L ≥ 81`.)

DIFFERENCE FROM THE TEXT. The text does not write these steps. `B` depends on `d`, the number `P` of
differences and `C₀` only; if `R < P` the differences are estimated by the supremum.
-/

open scoped NNReal ContDiff
open Finset

namespace Rg

variable {d M : ℕ}

/-- The projection of the lattice to the torus. -/
def con_pi (x : sY_Site d) : norm_Site d M := fun i => (x i : ZMod M)

/-- The periodic lift. -/
def con_lift (f : norm_Site d M → ℝ) : sY_Site d → ℝ := fun x => f (con_pi x)

lemma con_pi_add (x y : sY_Site d) : (con_pi (x + y) : norm_Site d M) = con_pi x + con_pi y := by
  ext i; simp [con_pi]

lemma con_pi_stp (b : Bool × Fin d) : (con_pi (sY_stp b) : norm_Site d M) =
    Pi.single b.2 (if b.1 then 1 else -1) := by
  ext i
  unfold con_pi sY_stp sY_e
  split_ifs <;> by_cases h : i = b.2 <;> simp [h]

lemma con_nab_append (l : List (Bool × Fin d)) (b : Bool × Fin d) (g : sY_Site d → ℝ) (x : sY_Site d) :
    sY_nab (l ++ [b]) g x = sY_nab l g (x + sY_stp b) - sY_nab l g x := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, sY_nab]; exact ih _

lemma con_diffs_lift (L : List (Fin d × Bool)) (f : norm_Site d M → ℝ) (x : sY_Site d) :
    (L.foldr (fun e T => norm_diff e ∘ₗ T) LinearMap.id : (norm_Site d M → ℝ) →ₗ[ℝ] _) f (con_pi x) =
      sY_nab (L.map Prod.swap).reverse (con_lift f) x := by
  induction L generalizing x with
  | nil => rfl
  | cons e L ih =>
    simp only [List.foldr_cons, List.map_cons, List.reverse_cons]
    rw [con_nab_append, ← ih, ← ih, con_pi_add, con_pi_stp]
    rfl

lemma con_pi_surj [NeZero M] (t : norm_Site d M) : ∃ x : sY_Site d, con_pi x = t :=
  ⟨fun i => ((t i).val : ℤ), by ext i; simp [con_pi]⟩

/-- The norm on the torus and on the lattice. -/
theorem con_Nm_iff [NeZero M] {h R : ℝ≥0} (hh : h ≠ 0) {P : ℕ} (f : norm_Site d M → ℝ) {a : ℝ}
    (ha : 0 ≤ a) : norm_Phi h R P f ≤ a ↔ sY_Nm P h R (con_lift f) a := by
  rw [norm_Phi_le_iff hh f ha]
  constructor
  · intro H l hl x
    have h1 := H l.length hl (fun i => ((l.map Prod.swap).reverse.get (i.cast (by simp)))) (con_pi x)
    have e : List.ofFn (fun i : Fin l.length => ((l.map Prod.swap).reverse.get (i.cast (by simp)))) =
        (l.map Prod.swap).reverse := by
      apply List.ext_get (by simp)
      intro n h1 h2
      simp
    rw [norm_diffs, e, con_diffs_lift] at h1
    simp only [List.map_reverse, List.map_map, List.reverse_reverse, Prod.swap_swap_eq, List.map_id] at h1
    rwa [mul_comm a] at h1
  · intro H q hq w t
    obtain ⟨x, rfl⟩ := con_pi_surj t
    rw [norm_diffs, con_diffs_lift, mul_comm a]
    have := H ((List.ofFn w).map Prod.swap).reverse (by simpa using hq) x
    simpa using this

lemma con_nab_sup {f : sY_Site d → ℝ} {a : ℝ} (hf : ∀ x, |f x| ≤ a) (l : List (Bool × Fin d))
    (x : sY_Site d) : |sY_nab l f x| ≤ 2 ^ l.length * a := by
  induction l generalizing f a with
  | nil => simpa [sY_nab] using hf x
  | cons b l ih =>
    refine (ih (f := fun x => f (x + sY_stp b) - f x) (a := 2 * a) fun x => ?_).trans_eq ?_
    · have := abs_sub (f (x + sY_stp b)) (f x)
      linarith [hf x, hf (x + sY_stp b)]
    · simp [pow_succ]; ring

/-- A function of compact support on the lattice, moved to the torus. -/
theorem con_wrap (d P : ℕ) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (M : ℕ) [NeZero M] (h R : ℝ≥0),
    h ≠ 0 → 1 ≤ R → (2 * C0 + 10) * R ≤ M → ∀ (z : Fin d → ℝ) (G : sY_Site d → ℝ) (A : ℝ), 0 ≤ A →
      sY_Nm P h R G A → (∀ x : sY_Site d, (∃ i, (C0 + 1) * R ≤ |(x i : ℝ) - z i|) → G x = 0) →
      ∃ g : norm_Site d M → ℝ, norm_Phi h R P g ≤ B * A ∧
        ∀ x : sY_Site d, (∀ i, |(x i : ℝ) - z i| ≤ C0 * R) → g (con_pi x) = G x := by
  refine ⟨1 + 2 ^ P * P ^ P, by linarith [show (0 : ℝ) ≤ 2 ^ P * P ^ P by positivity], ?_⟩
  intro M _ h R hh hR hM z G A hA hG hsupp
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hh0 : (0 : ℝ) < h := by positivity
  have hM0 : (0 : ℝ) < M := by nlinarith
  have hCR : 0 ≤ C0 * R := by positivity
  let a : Fin d → ℤ := fun i => ⌈z i - M / 2⌉
  let rep : norm_Site d M → sY_Site d := fun t i => a i + ((t i - (a i : ZMod M)).val : ℤ)
  have rep_pi : ∀ t, con_pi (rep t) = t := fun t => by ext i; simp [con_pi, rep]
  have rep_bd : ∀ t i, |(rep t i : ℝ) - z i| ≤ M / 2 := fun t i => by
    have h1 := Int.le_ceil (z i - M / 2)
    have h2 := Int.ceil_lt_add_one (z i - M / 2)
    have h3 : (((t i - (a i : ZMod M)).val : ℕ) : ℝ) ≤ M - 1 := by
      have := ZMod.val_lt (t i - (a i : ZMod M))
      have : (t i - (a i : ZMod M)).val + 1 ≤ M := this
      have : (((t i - (a i : ZMod M)).val + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast this
      push_cast at this; linarith
    have h4 : (0 : ℝ) ≤ (((t i - (a i : ZMod M)).val : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [rep]
    push_cast
    rw [abs_le]
    constructor <;> simp only [a] at * <;> linarith
  have agree : ∀ y : sY_Site d, (∀ i, |(y i : ℝ) - z i| < M - (C0 + 1) * R) →
      G (rep (con_pi y)) = G y := by
    intro y hy
    by_cases e : rep (con_pi y) = y
    · rw [e]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 e
    have hdvd : (M : ℤ) ∣ rep (con_pi y) i - y i := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact (congrFun (rep_pi (con_pi y)) i).symm
    have hge : (M : ℝ) ≤ |(rep (con_pi y) i : ℝ) - y i| := by
      have := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi)) ((dvd_abs _ _).2 hdvd)
      exact_mod_cast this
    have h1 := rep_bd (con_pi y) i
    have h2 := hy i
    have h3 := abs_sub_le (rep (con_pi y) i : ℝ) (z i) (y i)
    rw [abs_sub_comm (z i) (y i : ℝ)] at h3
    rw [hsupp _ ⟨i, by linarith⟩, hsupp _ ⟨i, by linarith⟩]
  refine ⟨fun t => G (rep t), ?_, fun x hx => agree x fun i => by have := hx i; linarith⟩
  have hB : (0 : ℝ) ≤ 2 ^ P * P ^ P := by positivity
  rw [con_Nm_iff hh _ (by positivity)]
  intro l hl x
  have hhA : 0 ≤ h * A := by positivity
  by_cases hPR : (P : ℝ) ≤ R
  · have hper : sY_nab l (con_lift fun t => G (rep t)) x =
        sY_nab l (con_lift fun t => G (rep t)) (rep (con_pi x)) := by
      have e : rep (con_pi x) = x + (rep (con_pi x) - x) := by abel
      have e0 : (con_pi (rep (con_pi x) - x) : norm_Site d M) = 0 := by
        have := con_pi_add (M := M) x (rep (con_pi x) - x)
        rw [← e, rep_pi] at this
        simpa using this.symm
      conv_rhs => rw [e, ← con_nab_shift]
      congr 1; ext y
      simp only [con_lift, con_pi_add, e0, add_zero]
    rw [hper, con_nab_congr l _ (f := con_lift fun t => G (rep t)) (g := G) fun y hy => agree y fun i => ?_]
    · refine (hG l hl _).trans ?_
      gcongr
      nlinarith
    · have h1 : |(y i : ℝ) - rep (con_pi x) i| ≤ l.length := by exact_mod_cast hy i
      have h2 : (l.length : ℝ) ≤ P := by exact_mod_cast hl
      have h3 := rep_bd (con_pi x) i
      have h4 := abs_sub_le (y i : ℝ) (rep (con_pi x) i) (z i)
      linarith
  · push Not at hPR
    have hP1 : (1 : ℝ) ≤ P := by linarith
    have h1 := con_nab_sup (f := con_lift fun t => G (rep t)) (a := h * A)
      (fun x => sY_nm_zero hG _) l x
    calc _ ≤ (P : ℝ) ^ l.length * (2 ^ l.length * (h * A)) := by gcongr
      _ ≤ (P : ℝ) ^ P * (2 ^ P * (h * A)) := by
        gcongr
        · norm_num
      _ ≤ _ := by linarith

/-- **Extension to the torus** of a function with bounds near `z`. -/
theorem con_ext (d P : ℕ) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (M : ℕ) [NeZero M] (h R : ℝ≥0),
    h ≠ 0 → 1 ≤ R → (2 * C0 + 10) * R ≤ M → ∀ (z : Fin d → ℝ) (g : sY_Site d → ℝ) (A : ℝ), 0 ≤ A →
      con_Lc P h R z ((C0 + 1 + 2 * P) * R) g A →
      ∃ G : norm_Site d M → ℝ, norm_Phi h R P G ≤ B * A ∧
        ∀ x : sY_Site d, (∀ i, |(x i : ℝ) - z i| ≤ C0 * R) → G (con_pi x) = g x := by
  obtain ⟨B1, h1, H1⟩ := con_cut d P hC0
  obtain ⟨B2, h2, H2⟩ := con_wrap d P hC0
  refine ⟨B2 * B1, by nlinarith, ?_⟩
  intro M _ h R hh hR hM z g A hA hg
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hle : (C0 + 1) * R + 2 * P ≤ (C0 + 1 + 2 * P) * R := by
    have : (P : ℝ) ≤ P * R := le_mul_of_one_le_right (Nat.cast_nonneg _) hR1
    linarith
  obtain ⟨G1, n1, e1, s1⟩ := H1 h R (by positivity) (by linarith) z g A hA
    (con_Lc_mono h.2 hg le_rfl hle)
  obtain ⟨G, n2, e2⟩ := H2 M h R hh hR hM z G1 (B1 * A) (by positivity) n1 s1
  exact ⟨G, n2.trans_eq (by ring), fun x hx => (e2 x hx).trans (e1 x hx)⟩

end Rg
