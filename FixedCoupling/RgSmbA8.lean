import FixedCoupling.RgNorm4
/-!
# P4, part 8: a discrete Sobolev inequality in `L^q` on the torus

`smb_sob`: `|f(x)|^q ≤ 16^q S⁻⁴ ∑_y ∑_{α} S^{|α|q} |∇^α f(y)|^q`, where `α` runs over products of at most one forward difference in every direction, `S ≤ M`.
-/
open Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rg
section
variable {M : ℕ} [NeZero M]

/-- One step in the direction `i`. -/
def smb_e (i : Fin 4) : norm_Site 4 M := Pi.single i 1

lemma smb_tele (f : norm_Site 4 M → ℝ) (i : Fin 4) (x : norm_Site 4 M) (j : ℕ) :
    f (x + j • smb_e i) = f x + ∑ l ∈ range j, norm_diff (i, true) f (x + l • smb_e i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    change _ = _ + (f (x + j • smb_e i + Pi.single i (if true then 1 else -1)) - f (x + j • smb_e i))
    rw [ite_eq_left rfl, succ_nsmul, ← add_assoc]; unfold smb_e; ring

/-- One direction, power `q`. -/
lemma smb_one {S q : ℕ} (S0 : 0 < S) (q0 : 1 ≤ q) (f : norm_Site 4 M → ℝ) (i : Fin 4) (x : norm_Site 4 M) :
    |f x| ^ q ≤ 2 ^ q * ((S : ℝ)⁻¹ * ∑ j ∈ range S, (|f (x + j • smb_e i)| ^ q + (S : ℝ) ^ q * |norm_diff (i, true) f (x + j • smb_e i)| ^ q)) := by
  have Sp : (0 : ℝ) < S := by exact_mod_cast S0
  set g : ℕ → ℝ := fun j => |f (x + j • smb_e i)| + S * |norm_diff (i, true) f (x + j • smb_e i)| with hg
  have g0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have h1 : |f x| ≤ (S : ℝ)⁻¹ * ∑ j ∈ range S, g j := by
    have h : ∀ j ∈ range S, |f x| ≤ |f (x + j • smb_e i)| + ∑ l ∈ range S, |norm_diff (i, true) f (x + l • smb_e i)| := fun j hj => by
      have e : f x = f (x + j • smb_e i) - ∑ l ∈ range j, norm_diff (i, true) f (x + l • smb_e i) := by have := smb_tele f i x j; linarith
      calc |f x| = |f (x + j • smb_e i) - ∑ l ∈ range j, norm_diff (i, true) f (x + l • smb_e i)| := by rw [← e]
        _ ≤ |f (x + j • smb_e i)| + |∑ l ∈ range j, norm_diff (i, true) f (x + l • smb_e i)| := abs_sub _ _
        _ ≤ _ := add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.1 hj).le) fun _ _ _ => abs_nonneg _))
    have h2 := sum_le_sum h
    rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h2
    rw [← div_eq_inv_mul, le_div_iff₀ Sp, hg, sum_add_distrib, ← mul_sum]
    linarith
  have h2 : ((S : ℝ)⁻¹ * ∑ j ∈ range S, g j) ^ q ≤ (S : ℝ)⁻¹ * ∑ j ∈ range S, g j ^ q := by
    have k := Real.pow_arith_mean_le_arith_mean_pow (range S) (fun _ => (S : ℝ)⁻¹) g (fun _ _ => by positivity) (by rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ Sp.ne']) (fun j _ => g0 j) q
    rwa [← mul_sum, ← mul_sum] at k
  have h3 : ∀ j, g j ^ q ≤ 2 ^ q * (|f (x + j • smb_e i)| ^ q + (S : ℝ) ^ q * |norm_diff (i, true) f (x + j • smb_e i)| ^ q) := fun j => by
    have k := add_pow_le (abs_nonneg (f (x + j • smb_e i))) (by positivity : 0 ≤ (S : ℝ) * |norm_diff (i, true) f (x + j • smb_e i)|) q
    refine k.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)) (by positivity)
  calc _ ≤ ((S : ℝ)⁻¹ * ∑ j ∈ range S, g j) ^ q := pow_le_pow_left₀ (abs_nonneg _) h1 q
    _ ≤ (S : ℝ)⁻¹ * ∑ j ∈ range S, 2 ^ q * (|f (x + j • smb_e i)| ^ q + (S : ℝ) ^ q * |norm_diff (i, true) f (x + j • smb_e i)| ^ q) :=
        h2.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h3 j) (by positivity))
    _ = _ := by rw [← mul_sum]; ring

/-- The sum over the differences in the directions of `m`. -/
noncomputable def smb_Gq (S q : ℕ) : List (Fin 4) → (norm_Site 4 M → ℝ) → norm_Site 4 M → ℝ
  | [], f => fun x => |f x| ^ q
  | i :: m, f => fun x => smb_Gq S q m f x + (S : ℝ) ^ q * smb_Gq S q m (norm_diff (i, true) f) x
/-- The averages in the directions of `m`. -/
noncomputable def smb_av (S : ℕ) : List (Fin 4) → (norm_Site 4 M → ℝ) → norm_Site 4 M → ℝ
  | [], g => g
  | i :: m, g => fun x => (S : ℝ)⁻¹ * ∑ j ∈ range S, smb_av S m g (x + j • smb_e i)

lemma smb_Gq_nn (S q : ℕ) (m : List (Fin 4)) : ∀ (f : norm_Site 4 M → ℝ) x, 0 ≤ smb_Gq S q m f x := by
  induction m with
  | nil => intro f x; exact pow_nonneg (abs_nonneg _) _
  | cons i m ih => intro f x; exact add_nonneg (ih _ _) (mul_nonneg (by positivity) (ih _ _))

lemma smb_av_add (S : ℕ) (m : List (Fin 4)) (g g' : norm_Site 4 M → ℝ) (c : ℝ) : ∀ x, smb_av S m (fun x => g x + c * g' x) x = smb_av S m g x + c * smb_av S m g' x := by
  induction m with
  | nil => intro x; rfl
  | cons i m ih =>
    intro x
    unfold smb_av
    simp only [ih, sum_add_distrib, ← mul_sum]; ring

lemma smb_iter {S q : ℕ} (S0 : 0 < S) (q0 : 1 ≤ q) (m : List (Fin 4)) : ∀ (f : norm_Site 4 M → ℝ) x, |f x| ^ q ≤ (2 ^ q) ^ m.length * smb_av S m (smb_Gq S q m f) x := by
  induction m with
  | nil => intro f x; simp [smb_av, smb_Gq]
  | cons i m ih =>
    intro f x
    refine (smb_one S0 q0 f i x).trans ?_
    have : ∀ y, |f y| ^ q + (S : ℝ) ^ q * |norm_diff (i, true) f y| ^ q ≤ (2 ^ q) ^ m.length * smb_av S m (smb_Gq S q (i :: m) f) y := fun y => by
      have e : smb_Gq S q (i :: m) f = fun x => smb_Gq S q m f x + (S : ℝ) ^ q * smb_Gq S q m (norm_diff (i, true) f) x := rfl
      rw [e, smb_av_add]
      have h1 := ih f y
      have h2 := mul_le_mul_of_nonneg_left (ih (norm_diff (i, true) f) y) (by positivity : (0 : ℝ) ≤ (S : ℝ) ^ q)
      calc _ ≤ _ := add_le_add h1 h2
        _ = _ := by ring
    calc _ ≤ 2 ^ q * ((S : ℝ)⁻¹ * ∑ j ∈ range S, (2 ^ q) ^ m.length * smb_av S m (smb_Gq S q (i :: m) f) (x + j • smb_e i)) := by
          gcongr with j _; exact this _
      _ = _ := by
          rw [← mul_sum]
          change _ = (2 ^ q) ^ (m.length + 1) * ((S : ℝ)⁻¹ * ∑ j ∈ range S, smb_av S m (smb_Gq S q (i :: m) f) (x + j • smb_e i))
          ring

/-- The average over a cube against the sum over the torus. -/
lemma smb_av_sum {S : ℕ} (SM : S ≤ M) {g : norm_Site 4 M → ℝ} (g0 : ∀ x, 0 ≤ g x) (x : norm_Site 4 M) : smb_av S [0, 1, 2, 3] g x ≤ ((S : ℝ) ^ 4)⁻¹ * ∑ y, g y := by
  classical
  have e : smb_av S [0, 1, 2, 3] g x = ((S : ℝ) ^ 4)⁻¹ * ∑ p ∈ range S ×ˢ range S ×ˢ range S ×ˢ range S, g (x + p.1 • smb_e 0 + p.2.1 • smb_e 1 + p.2.2.1 • smb_e 2 + p.2.2.2 • smb_e 3) := by
    simp only [sum_product, smb_av, ← mul_sum]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have inj : Set.InjOn (fun p : ℕ × ℕ × ℕ × ℕ => x + p.1 • smb_e 0 + p.2.1 • smb_e 1 + p.2.2.1 • smb_e 2 + p.2.2.2 • (smb_e 3 : norm_Site 4 M)) (range S ×ˢ range S ×ˢ range S ×ˢ range S : Finset _) := by
    rintro ⟨a, b, c, d⟩ hp ⟨a', b', c', d'⟩ hp' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hp hp'
    have cast : ∀ {u v : ℕ}, u < S → v < S → (u : ZMod M) = v → u = v := fun {u v} hu hv h => by
      have := (ZMod.natCast_eq_natCast_iff' u v M).1 h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have k0 := congrFun h 0; have k1 := congrFun h 1; have k2 := congrFun h 2; have k3 := congrFun h 3
    simp [smb_e, Pi.single_apply] at k0 k1 k2 k3
    rw [cast hp.1 hp'.1 k0, cast hp.2.1 hp'.2.1 k1, cast hp.2.2.1 hp'.2.2.1 k2, cast hp.2.2.2 hp'.2.2.2 k3]
  rw [← sum_image (f := g) inj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => g0 y

/-- **The discrete Sobolev inequality.** -/
theorem smb_sob {S q : ℕ} (S0 : 0 < S) (SM : S ≤ M) (q0 : 1 ≤ q) (f : norm_Site 4 M → ℝ) (x : norm_Site 4 M) :
    |f x| ^ q ≤ (2 ^ q) ^ 4 * (((S : ℝ) ^ 4)⁻¹ * ∑ y, smb_Gq S q [0, 1, 2, 3] f y) :=
  (smb_iter S0 q0 [0, 1, 2, 3] f x).trans (mul_le_mul_of_nonneg_left (smb_av_sum SM (smb_Gq_nn S q _ f) x) (by positivity))

lemma smb_diffs_cons {n : ℕ} (e : Fin 4 × Bool) (w : Fin n → Fin 4 × Bool) (f : norm_Site 4 M → ℝ) : norm_diff e (norm_diffs w f) = norm_diffs (Fin.cons e w : Fin (n + 1) → Fin 4 × Bool) f := by
  unfold norm_diffs; rw [List.ofFn_succ]; simp

/-- A linear functional with a bound for all differences bounds the sum. `I` is an expectation. -/
lemma smb_Gq_E {Ω : Type*} (I : (Ω → ℝ) → ℝ) (Ia : ∀ f g : Ω → ℝ, ∀ c : ℝ, 0 ≤ c → (∀ o, 0 ≤ f o) → (∀ o, 0 ≤ g o) → I (fun o => f o + c * g o) ≤ I f + c * I g) {S q K : ℕ} {B : ℝ} {χ : Ω → norm_Site 4 M → ℝ} (y : norm_Site 4 M)
    (h : ∀ n ≤ K, ∀ w : Fin n → Fin 4 × Bool, ((S : ℝ) ^ n) ^ q * I (fun o => |norm_diffs w (χ o) y| ^ q) ≤ B) (m : List (Fin 4)) :
    ∀ (n : ℕ), n + m.length ≤ K → ∀ w : Fin n → Fin 4 × Bool, ((S : ℝ) ^ n) ^ q * I (fun o => smb_Gq S q m (norm_diffs w (χ o)) y) ≤ 2 ^ m.length * B := by
  induction m with
  | nil => intro n hn w; simpa [smb_Gq] using h n (by simpa using hn) w
  | cons i m ih =>
    intro n hn w
    rw [List.length_cons] at hn
    have h1 := ih n (by omega) w
    have h2 := ih (n + 1) (by omega) (Fin.cons (i, true) w)
    have h3 := Ia (fun o => smb_Gq S q m (norm_diffs w (χ o)) y) (fun o => smb_Gq S q m (norm_diffs (Fin.cons (i, true) w : Fin (n + 1) → _) (χ o)) y) ((S : ℝ) ^ q) (by positivity)
      (fun o => smb_Gq_nn _ _ _ _ _) fun o => smb_Gq_nn _ _ _ _ _
    simp only [smb_Gq, smb_diffs_cons]
    calc _ ≤ ((S : ℝ) ^ n) ^ q * (_ + _) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((S : ℝ) ^ n) ^ q * I (fun o => smb_Gq S q m (norm_diffs w (χ o)) y) + ((S : ℝ) ^ (n + 1)) ^ q * I (fun o => smb_Gq S q m (norm_diffs (Fin.cons (i, true) w : Fin (n + 1) → _) (χ o)) y) := by
          rw [pow_succ, mul_pow]; ring
      _ ≤ 2 ^ m.length * B + 2 ^ m.length * B := add_le_add h1 h2
      _ = _ := by rw [List.length_cons, pow_succ]; ring
end
end Rg
