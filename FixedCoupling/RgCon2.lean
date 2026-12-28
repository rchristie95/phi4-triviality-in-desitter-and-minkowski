import FixedCoupling.RgSY10

/-!
Tools on the lattice `ℤ^d` for Step 1 of **Proposition 8 (T2)** of `notes/t2_t4_norms.md`.

* `con_Lc p h R z ρ g A`: the function `g` satisfies `R^q |D^q g| ≤ h A`, `q ≤ p`, at the sites within
  distance `ρ` of `z` (all products of forward and backward differences). This is what the text uses
  about `P_(i,k)` and `e_i` "near `X`".
* `con_cut`: "with a cutoff on the scale of the blocks (sites outside `X^□` do not matter)": a function
  with such local bounds agrees near `z` with one of compact support and the same bounds everywhere, up
  to a constant that depends on `d`, `p` and the size of the region only.
* `con_path`: "sum the differences along paths".
* `con_taylor`: Taylor's formula on the lattice with remainder: if the forward differences of order less
  than 3 vanish at `x₀` and those of order 3 are at most `T`, those of order `m < 3` are at most
  `(d ρ)^(3 - m) T` at distance `ρ`; the same with 1 in place of 3 is `con_path`.

DIFFERENCE FROM THE TEXT. Any dimension. The text writes only the outline of these steps.
-/

open Finset

namespace Rg

variable {d : ℕ}

/-! ### Products of differences -/

lemma con_nab_shift (l : List (Bool × Fin d)) (f : sY_Site d → ℝ) (s x : sY_Site d) :
    sY_nab l (fun y => f (y + s)) x = sY_nab l f (x + s) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    simp only [sY_nab]
    rw [← ih]
    congr 1; ext y; rw [add_right_comm]

lemma con_nab_add (l : List (Bool × Fin d)) (f g : sY_Site d → ℝ) (x : sY_Site d) :
    sY_nab l (fun y => f y + g y) x = sY_nab l f x + sY_nab l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons b l ih =>
    simp only [sY_nab]
    rw [← ih]
    congr 1; ext y; ring

lemma con_nab_smul (l : List (Bool × Fin d)) (c : ℝ) (f : sY_Site d → ℝ) (x : sY_Site d) :
    sY_nab l (fun y => c * f y) x = c * sY_nab l f x := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    simp only [sY_nab]
    rw [← ih]
    congr 1; ext y; ring

lemma con_nab_sub (l : List (Bool × Fin d)) (f g : sY_Site d → ℝ) (x : sY_Site d) :
    sY_nab l (fun y => f y - g y) x = sY_nab l f x - sY_nab l g x := by
  have := con_nab_add l f (fun y => (-1) * g y) x
  rw [con_nab_smul] at this
  rw [show (fun y => f y - g y) = fun y => f y + (-1) * g y by ext; ring, this]; ring

lemma con_nab_sum {ι : Type*} (s : Finset ι) (l : List (Bool × Fin d)) (f : ι → sY_Site d → ℝ)
    (x : sY_Site d) : sY_nab l (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, sY_nab l (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := con_nab_smul l 0 (fun _ => 0) x
    simpa using this
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [con_nab_add, ih]

lemma con_nab_zero (l : List (Bool × Fin d)) (x : sY_Site d) : sY_nab l (fun _ => 0) x = 0 := by
  have := con_nab_smul l 0 (fun _ => 0) x
  simpa using this

lemma con_stp_le (b : Bool × Fin d) (i : Fin d) : |sY_stp b i| ≤ 1 := by
  unfold sY_stp sY_e
  split_ifs <;> simp only [Pi.neg_apply, Pi.single_apply] <;> split_ifs <;> simp

/-- `D^l f(x)` depends on `f` near `x` only. -/
lemma con_nab_congr (l : List (Bool × Fin d)) {f g : sY_Site d → ℝ} (x : sY_Site d)
    (h : ∀ y, (∀ i, |y i - x i| ≤ (l.length : ℤ)) → f y = g y) : sY_nab l f x = sY_nab l g x := by
  induction l generalizing f g with
  | nil => exact h x (by simp)
  | cons b l ih =>
    refine ih fun y hy => ?_
    rw [h y fun i => (hy i).trans (by simp), h (y + sY_stp b) fun i => ?_]
    have e : (y + sY_stp b) i - x i = (y i - x i) + sY_stp b i := by simp; ring
    rw [e]
    exact (abs_add_le _ _).trans (by simpa using add_le_add (hy i) (con_stp_le b i))

/-- Backward differences are forward differences at a shifted site, up to the sign. -/
lemma con_fwd (l : List (Bool × Fin d)) (g : sY_Site d → ℝ) (x : sY_Site d) :
    ∃ y, (∀ i, |y i - x i| ≤ (l.length : ℤ)) ∧
      |sY_nab l g x| = |sY_nab (l.map fun b => (true, b.2)) g y| := by
  induction l generalizing g with
  | nil => exact ⟨x, by simp, rfl⟩
  | cons b l ih =>
    obtain ⟨y, hy, e⟩ := ih fun x => g (x + sY_stp b) - g x
    obtain ⟨b, μ⟩ := b
    cases b with
    | true => exact ⟨y, fun i => (hy i).trans (by simp), e⟩
    | false =>
      refine ⟨y + sY_stp (false, μ), fun i => ?_, ?_⟩
      · have e : (y + sY_stp (false, μ)) i - x i = (y i - x i) + sY_stp (false, μ) i := by simp; ring
        rw [e]
        exact (abs_add_le _ _).trans (by simpa using add_le_add (hy i) (con_stp_le _ i))
      · simp only [sY_nab, List.map_cons]
        rw [e, ← con_nab_shift, ← abs_neg, ← neg_one_mul, ← con_nab_smul]
        congr 2; ext w
        have : w + sY_stp (false, μ) + sY_stp (true, μ) = w := by simp [sY_stp]
        rw [this]; ring

/-- The Leibniz rule for differences, as a bound at one site. -/
lemma con_nab_mul {R : ℝ} (hR : 0 < R) (l : List (Bool × Fin d)) (x0 : sY_Site d)
    {χ g : sY_Site d → ℝ} {A B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ l' : List (Bool × Fin d), l'.length ≤ l.length → ∀ x, R ^ l'.length * |sY_nab l' χ x| ≤ B)
    (h2 : ∀ l' : List (Bool × Fin d), l'.length ≤ l.length → ∀ x,
      (∀ i, |x i - x0 i| ≤ (l.length : ℤ) - l'.length) → R ^ l'.length * |sY_nab l' g x| ≤ A) :
    R ^ l.length * |sY_nab l (fun x => χ x * g x) x0| ≤ 2 ^ l.length * (B * A) := by
  induction l generalizing χ g A B with
  | nil =>
    have a := h1 [] le_rfl x0
    have b := h2 [] le_rfl x0 (by simp)
    simp only [sY_nab, List.length_nil, pow_zero, one_mul] at a b ⊢
    exact sY_abs_mul_le a b
  | cons b l ih =>
    have e : (fun x => χ (x + sY_stp b) * g (x + sY_stp b) - χ x * g x) = fun x =>
        (fun x => χ (x + sY_stp b) - χ x) x * (fun x => g (x + sY_stp b)) x +
          χ x * (fun x => g (x + sY_stp b) - g x) x := by ext x; ring
    have i1 := ih (χ := fun x => χ (x + sY_stp b) - χ x) (g := fun x => g (x + sY_stp b))
      (B := B / R) (A := A) (by positivity)
      (fun l' hl x => by
        have := h1 (b :: l') (by simpa using hl) x
        simp only [sY_nab, List.length_cons, pow_succ] at this
        rw [le_div_iff₀ hR]; linarith)
      (fun l' hl x hx => by
        rw [con_nab_shift]
        refine h2 l' (hl.trans (by simp)) _ fun i => ?_
        have e : (x + sY_stp b) i - x0 i = (x i - x0 i) + sY_stp b i := by simp; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        have := con_stp_le b i; have := hx i; push_cast [List.length_cons]; linarith)
    have i2 := ih (χ := χ) (g := fun x => g (x + sY_stp b) - g x) (B := B) (A := A / R) hB
      (fun l' hl x => h1 l' (hl.trans (by simp)) x)
      (fun l' hl x hx => by
        have := h2 (b :: l') (by simpa using hl) x (fun i => by
          have := hx i; push_cast [List.length_cons]; linarith)
        simp only [sY_nab, List.length_cons, pow_succ] at this
        rw [le_div_iff₀ hR]; linarith)
    simp only [sY_nab, List.length_cons]
    rw [e, con_nab_add]
    calc _ ≤ R ^ (l.length + 1) * (|sY_nab l (fun x => (fun x => χ (x + sY_stp b) - χ x) x *
          (fun x => g (x + sY_stp b)) x) x0| + |sY_nab l (fun x => χ x *
          (fun x => g (x + sY_stp b) - g x) x) x0|) := by gcongr; exact abs_add_le _ _
      _ ≤ R * (2 ^ l.length * (B / R * A) + 2 ^ l.length * (B * (A / R))) := by
          rw [pow_succ, mul_comm _ R, mul_assoc, mul_add]; gcongr
      _ = _ := by field_simp; ring

/-! ### Local bounds and cutoffs -/

/-- `R^q |D^q g(x)| ≤ h A` for `q ≤ p` and `|x - z| ≤ ρ`. -/
def con_Lc (p : ℕ) (h R : ℝ) (z : Fin d → ℝ) (ρ : ℝ) (g : sY_Site d → ℝ) (A : ℝ) : Prop :=
  ∀ l : List (Bool × Fin d), l.length ≤ p → ∀ x : sY_Site d, (∀ i, |(x i : ℝ) - z i| ≤ ρ) →
    R ^ l.length * |sY_nab l g x| ≤ h * A

lemma con_Lc_mono {p : ℕ} {h R ρ ρ' : ℝ} {z : Fin d → ℝ} {g : sY_Site d → ℝ} {A A' : ℝ} (hh : 0 ≤ h)
    (hg : con_Lc p h R z ρ g A) (hA : A ≤ A') (hρ : ρ' ≤ ρ) : con_Lc p h R z ρ' g A' :=
  fun l hl x hx => (hg l hl x fun i => (hx i).trans hρ).trans (by gcongr)

lemma con_Lc_sum {ι : Type*} (s : Finset ι) {p : ℕ} {h R ρ : ℝ} (hR : 0 ≤ R) {z : Fin d → ℝ}
    {g : ι → sY_Site d → ℝ} {A : ι → ℝ} (hg : ∀ i ∈ s, con_Lc p h R z ρ (g i) (A i)) :
    con_Lc p h R z ρ (fun y => ∑ i ∈ s, g i y) (∑ i ∈ s, A i) := by
  intro l hl x hx
  rw [con_nab_sum, Finset.mul_sum]
  calc _ ≤ R ^ l.length * ∑ i ∈ s, |sY_nab l (g i) x| := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, R ^ l.length * |sY_nab l (g i) x| := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i hi => hg i hi l hl x hx

lemma con_Lc_smul {p : ℕ} {h R ρ : ℝ} (hR : 0 ≤ R) {z : Fin d → ℝ} {g : sY_Site d → ℝ} {A c t : ℝ}
    (hg : con_Lc p h R z ρ g A) (hc : |c| ≤ t) :
    con_Lc p h R z ρ (fun y => c * g y) (t * A) := by
  intro l hl x hx
  rw [con_nab_smul, abs_mul]
  calc _ = |c| * (R ^ l.length * |sY_nab l g x|) := by ring
    _ ≤ t * (h * A) := mul_le_mul hc (hg l hl x hx) (by positivity) ((abs_nonneg _).trans hc)
    _ = _ := by ring

/-- A function with bounds everywhere, that agrees with `g` on a larger region, gives local bounds. -/
lemma con_Lc_of_Nm {p : ℕ} {h R ρ ρ' : ℝ} {z : Fin d → ℝ} {f g : sY_Site d → ℝ} {A : ℝ}
    (hf : sY_Nm p h R f A) (hρ : ρ + p ≤ ρ')
    (e : ∀ x : sY_Site d, (∀ i, |(x i : ℝ) - z i| ≤ ρ') → f x = g x) : con_Lc p h R z ρ g A := by
  intro l hl x hx
  rw [← con_nab_congr l x (f := f) fun y hy => e y fun i => ?_]
  · exact hf l hl x
  · have h1 : |(y i : ℝ) - x i| ≤ l.length := by exact_mod_cast hy i
    have h2 : (l.length : ℝ) ≤ p := by exact_mod_cast hl
    calc |(y i : ℝ) - z i| = |((y i : ℝ) - x i) + (x i - z i)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by have := hx i; linarith

/-- **Cutoff on the scale of the blocks.** -/
theorem con_cut (d p : ℕ) {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ B : ℝ, 1 ≤ B ∧ ∀ (h R : ℝ), 0 < h → 0 < R →
    ∀ (z : Fin d → ℝ) (g : sY_Site d → ℝ) (A : ℝ), 0 ≤ A →
      con_Lc p h R z ((C0 + 1) * R + 2 * p) g A → ∃ G : sY_Site d → ℝ, sY_Nm p h R G (B * A) ∧
        (∀ x : sY_Site d, (∀ i, |(x i : ℝ) - z i| ≤ C0 * R) → G x = g x) ∧
        ∀ x : sY_Site d, (∃ i, (C0 + 1) * R ≤ |(x i : ℝ) - z i|) → G x = 0 := by
  let χ : ContDiffBump (0 : Fin d → ℝ) := ⟨C0 + 1 / 2, C0 + 1, by positivity, by linarith⟩
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (χ : (Fin d → ℝ) → ℝ) := χ.contDiff
  obtain ⟨B, hB0, hB⟩ := sY_deriv_bdd hχ χ.hasCompactSupport p
  refine ⟨2 ^ p * (B + 1), ?_, ?_⟩
  · have : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    nlinarith
  intro h R hh hR z g A hA hg
  let c : sY_Site d → ℝ := fun x => 1 * χ fun i => ((x i : ℝ) - z i) / R
  have hc : sY_Nm p 1 R c (B * 1 / 1) := sY_nm_scale hχ hB one_pos hR zero_le_one z
  have hout : ∀ x : sY_Site d, (∃ i, (C0 + 1) * R ≤ |(x i : ℝ) - z i|) → c x = 0 := by
    rintro x ⟨i, hi⟩
    simp only [c, one_mul]
    refine χ.zero_of_le_dist ?_
    rw [dist_zero_right]
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, le_div_iff₀ hR]
    exact hi
  refine ⟨fun x => c x * g x, ?_, fun x hx => ?_, fun x hx => by simp [hout x hx]⟩
  · intro l hl x
    have hl' : (l.length : ℝ) ≤ p := by exact_mod_cast hl
    by_cases hx : ∀ i, |(x i : ℝ) - z i| ≤ (C0 + 1) * R + p
    · refine (con_nab_mul hR l x (B := B + 1) (A := h * A) (by positivity)
        (fun l' hl' y => (hc l' (hl'.trans hl) y).trans (by linarith))
        (fun l' hl' y hy => hg l' (hl'.trans hl) y fun i => ?_)).trans ?_
      · have h1 : |(y i : ℝ) - x i| ≤ (l.length : ℝ) - l'.length := by exact_mod_cast hy i
        have h3 : (0 : ℝ) ≤ l'.length := Nat.cast_nonneg _
        calc |(y i : ℝ) - z i| = |((y i : ℝ) - x i) + (x i - z i)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ ≤ _ := by have := hx i; linarith
      · have : (2 : ℝ) ^ l.length ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hl
        calc _ ≤ 2 ^ p * ((B + 1) * (h * A)) := by gcongr
          _ = _ := by ring
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      rw [con_nab_congr l x (g := fun _ => 0), con_nab_zero]
      · simp; positivity
      · intro y hy
        rw [hout y ⟨i, ?_⟩, zero_mul]
        have h1 : |(y i : ℝ) - x i| ≤ l.length := by exact_mod_cast hy i
        have h2 : |(x i : ℝ) - z i| ≤ |(y i : ℝ) - x i| + |(y i : ℝ) - z i| := by
          rw [abs_sub_comm (y i : ℝ) (x i)]
          exact (abs_sub_le _ (y i : ℝ) _)
        linarith
  · have : c x = 1 := by
      simp only [c, one_mul]
      refine χ.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR]
      refine (hx i).trans ?_
      gcongr
      change C0 ≤ C0 + 1 / 2
      linarith
    simp [this]

/-! ### Summing differences along paths -/

theorem con_path (g : sY_Site d → ℝ) (x0 : sY_Site d) {ρ B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : sY_Site d, (∀ i, |(x i : ℝ) - x0 i| ≤ ρ) → ∀ μ, |g (x + sY_e μ) - g x| ≤ B)
    (x : sY_Site d) (hx : ∀ i, |(x i : ℝ) - x0 i| ≤ ρ) : |g x - g x0| ≤ d * ρ * B := by
  have key : ∀ (n : ℕ) (x : sY_Site d), (∀ i, |(x i : ℝ) - x0 i| ≤ ρ) →
      ∑ i, (x i - x0 i).natAbs = n → |g x - g x0| ≤ n * B := by
    intro n
    induction n with
    | zero =>
      intro x _ hn
      have : x = x0 := by
        ext i
        have := (Finset.sum_eq_zero_iff.1 hn) i (Finset.mem_univ i)
        omega
      simp [this]
    | succ n ih =>
      intro x hx hn
      obtain ⟨μ, hμ⟩ : ∃ μ, x μ ≠ x0 μ := by
        by_contra hcon
        push Not at hcon
        simp [hcon] at hn
      have hstep : ∀ (s : ℤ), (s = 1 ∨ s = -1) → (x μ + s - x0 μ).natAbs + 1 = (x μ - x0 μ).natAbs →
          |g (x + Pi.single μ s) - g x0| ≤ n * B ∧
          ∀ i, |((x + Pi.single μ s : sY_Site d) i : ℝ) - x0 i| ≤ ρ := by
        intro s hs h1
        have hb : ∀ i, |((x + Pi.single μ s : sY_Site d) i : ℝ) - x0 i| ≤ ρ := by
          intro i
          by_cases hi : i = μ
          · subst hi
            refine le_trans ?_ (hx i)
            have : |x i + s - x0 i| ≤ |x i - x0 i| := by
              rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; omega
            simp only [Pi.add_apply, Pi.single_eq_same]
            exact_mod_cast this
          · simpa [Pi.single_apply, hi] using hx i
        refine ⟨ih _ hb ?_, hb⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)] at hn ⊢
        have : ∑ i ∈ univ.erase μ, ((x + Pi.single μ s : sY_Site d) i - x0 i).natAbs =
            ∑ i ∈ univ.erase μ, (x i - x0 i).natAbs := Finset.sum_congr rfl fun i hi => by
          simp [Finset.ne_of_mem_erase hi]
        rw [this]
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      push_cast
      rcases lt_or_gt_of_ne hμ with hlt | hgt
      · obtain ⟨h1, _⟩ := hstep 1 (.inl rfl) (by omega)
        have h2 := h x hx μ
        rw [abs_sub_comm] at h2
        have := (abs_sub_le (g x) (g (x + sY_e μ)) (g x0))
        have h1 : |g (x + sY_e μ) - g x0| ≤ n * B := h1
        linarith
      · obtain ⟨h1, h3⟩ := hstep (-1) (.inr rfl) (by omega)
        have h2 := h _ h3 μ
        have e : x + Pi.single μ (-1) + sY_e μ = x := by
          ext i; simp [sY_e, Pi.single_apply]; split_ifs <;> simp
        rw [e] at h2
        have := (abs_sub_le (g x) (g (x + Pi.single μ (-1))) (g x0))
        linarith
  refine (key _ x hx rfl).trans ?_
  gcongr
  push_cast
  refine (Finset.sum_le_card_nsmul _ _ ρ fun i _ => ?_).trans_eq (by simp)
  rw [Nat.cast_natAbs]; push_cast; exact hx i

/-- **Taylor's formula with remainder on the lattice**, order 3: bounds of the remainder and its first
and second forward differences. -/
theorem con_taylor (e : sY_Site d → ℝ) (x0 : sY_Site d) {ρ T : ℝ} (hρ : 0 ≤ ρ) (hT : 0 ≤ T)
    (h0 : e x0 = 0) (h1 : ∀ μ, sY_nab [(true, μ)] e x0 = 0)
    (h2 : ∀ μ ν, sY_nab [(true, μ), (true, ν)] e x0 = 0)
    (h3 : ∀ μ ν κ x, |sY_nab [(true, μ), (true, ν), (true, κ)] e x| ≤ T)
    (x : sY_Site d) (hx : ∀ i, |(x i : ℝ) - x0 i| ≤ ρ) :
    |e x| ≤ (d * ρ) ^ 3 * T ∧ (∀ μ, |sY_nab [(true, μ)] e x| ≤ (d * ρ) ^ 2 * T) ∧
      ∀ μ ν, |sY_nab [(true, μ), (true, ν)] e x| ≤ d * ρ * T := by
  have b2 : ∀ x : sY_Site d, (∀ i, |(x i : ℝ) - x0 i| ≤ ρ) → ∀ μ ν,
      |sY_nab [(true, μ), (true, ν)] e x| ≤ d * ρ * T := fun x hx μ ν => by
    have := con_path (sY_nab [(true, μ), (true, ν)] e) x0 hT (fun x _ κ => by
      simpa [sY_nab, sY_stp] using h3 μ ν κ x) x hx
    rwa [h2, sub_zero] at this
  have b1 : ∀ x : sY_Site d, (∀ i, |(x i : ℝ) - x0 i| ≤ ρ) → ∀ μ,
      |sY_nab [(true, μ)] e x| ≤ (d * ρ) ^ 2 * T := fun x hx μ => by
    have := con_path (sY_nab [(true, μ)] e) x0 (B := d * ρ * T) (by positivity) (fun x hx ν => by
      simpa [sY_nab, sY_stp] using b2 x hx μ ν) x hx
    rw [h1, sub_zero] at this
    exact this.trans_eq (by ring)
  refine ⟨?_, b1 x hx, b2 x hx⟩
  have := con_path e x0 (B := (d * ρ) ^ 2 * T) (by positivity) (fun x hx ν => by
      simpa [sY_nab, sY_stp] using b1 x hx ν) x hx
  rw [h0, sub_zero] at this
  exact this.trans_eq (by ring)

end Rg
