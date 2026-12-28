import FixedCoupling.RgNorm8

/-!
Tools for Lemmas 5, 6 and 7 of `notes/t2_t4_norms.md` (Section 4): cutoffs and partitions of unity on the
lattice at the scale of the blocks, with constants that do not depend on the side `R ≥ 1` of the blocks.

* `sob_D l f` is the product of the differences in the list `l` of steps `± eᵢ`, for functions on `ℤ^d`.
  `sob_Phi_iff` writes the norm `Φ` on the torus with the lift of the function to `ℤ^d`.
* `sob_T R P f` is a mollifier: the average of `f` over `[0, R]^d`-translates, `P + 1` averages over `R/(P+1) + 1`
  sites in every direction. `sob_T_bound`: every difference costs `2(P+1)/R`, up to order `P`.
* `sob_prod` is the Leibniz rule for families of functions, with bounds near the supports only.
* `sob_ext`: a function on `ℤ^d` with bounded differences near a cube that does not wind around the torus agrees
  on this cube with a function on the torus of comparable norm.
* `sob_glue`: gluing of functions on the torus.

Difference from the text: the text takes smooth cutoffs and a partition of unity into blocks. Here cutoffs are averages of
indicator functions, and the partition of unity is indexed by the sites and not by the blocks. So single sites
(`R = 1`) need no separate argument.
-/

open scoped NNReal ENNReal
open Finset

namespace Rg

variable {d : ℕ}

/-- The step `± eᵢ` in `ℤ^d`. -/
def sob_st (e : Fin d × Bool) : Fin d → ℤ := Pi.single e.1 (if e.2 then 1 else -1)

/-- A difference on `ℤ^d`. -/
def sob_d (e : Fin d × Bool) (f : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → ℝ := fun x => f (x + sob_st e) - f x

/-- A product of differences on `ℤ^d`. -/
def sob_D : List (Fin d × Bool) → ((Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ
  | [], f => f
  | e :: l, f => sob_D l (sob_d e f)

theorem sob_D_add (l : List (Fin d × Bool)) : ∀ f g : (Fin d → ℤ) → ℝ,
    sob_D l (fun x => f x + g x) = fun x => sob_D l f x + sob_D l g x := by
  induction l with
  | nil => intro f g; rfl
  | cons e l ih =>
    intro f g
    have : sob_d e (fun x => f x + g x) = fun x => sob_d e f x + sob_d e g x := by
      funext x; simp only [sob_d]; ring
    simp only [sob_D, this, ih]

theorem sob_D_shift (l : List (Fin d × Bool)) : ∀ (f : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ),
    sob_D l (fun x => f (x + v)) = fun x => sob_D l f (x + v) := by
  induction l with
  | nil => intro f v; rfl
  | cons e l ih =>
    intro f v
    have : sob_d e (fun x => f (x + v)) = fun x => sob_d e f (x + v) := by
      funext x; simp only [sob_d]; rw [add_right_comm]
    simp only [sob_D, this, ih]

theorem sob_D_snoc (l : List (Fin d × Bool)) : ∀ (e : Fin d × Bool) (f : (Fin d → ℤ) → ℝ),
    sob_D (l ++ [e]) f = sob_d e (sob_D l f) := by
  induction l with
  | nil => intro e f; rfl
  | cons a l ih => intro e f; simp only [List.cons_append, sob_D, ih]

theorem sob_D_neg (l : List (Fin d × Bool)) (f : (Fin d → ℤ) → ℝ) :
    sob_D l (fun x => -f x) = fun x => -sob_D l f x := by
  have h0 : sob_D l (fun _ => (0 : ℝ)) = fun _ => 0 := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have : sob_d e (fun _ => (0 : ℝ)) = fun _ => 0 := by funext x; simp [sob_d]
      simp only [sob_D, this, ih]
  have h1 := sob_D_add l f (fun x => -f x)
  simp only [add_neg_cancel] at h1
  rw [h0] at h1
  funext x
  have := congrFun h1 x
  linarith

/-! ### The lift from the torus -/

section lift
variable {M : ℕ}

/-- The projection `ℤ^d → (ℤ/M)^d`. -/
def sob_pi (M : ℕ) (n : Fin d → ℤ) : norm_Site d M := fun i => (n i : ZMod M)

theorem sob_pi_add (n m : Fin d → ℤ) : sob_pi M (n + m) = sob_pi M n + sob_pi M m := by
  funext i; simp [sob_pi]

theorem sob_pi_st (e : Fin d × Bool) :
    sob_pi M (sob_st e) = (Pi.single e.1 (if e.2 then 1 else -1) : norm_Site d M) := by
  funext i
  simp only [sob_pi, sob_st]
  by_cases h : i = e.1
  · subst h; cases e.2 <;> simp
  · simp [h]

/-- A representative. -/
def sob_lift [NeZero M] (x : norm_Site d M) : Fin d → ℤ := fun i => ((x i).val : ℤ)

theorem sob_pi_lift [NeZero M] (x : norm_Site d M) : sob_pi M (sob_lift x) = x := by
  funext i; simp [sob_pi, sob_lift]

theorem sob_pi_eq_iff {n m : Fin d → ℤ} :
    sob_pi M n = sob_pi M m ↔ ∃ k : Fin d → ℤ, n = m + (M : ℤ) • k := by
  constructor
  · intro h
    have h1 : ∀ i, ∃ k : ℤ, n i - m i = M * k := fun i => by
      have := congrFun h i
      simp only [sob_pi] at this
      have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub (m i) (n i) M).1 this.symm
      exact h2
    choose k hk using h1
    refine ⟨k, funext fun i => ?_⟩
    have := hk i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · rintro ⟨k, rfl⟩
    funext i; simp [sob_pi]

theorem sob_diff_ap [NeZero M] (e : Fin d × Bool) (g : norm_Site d M → ℝ) (y : norm_Site d M) :
    norm_diff e g y = g (y + Pi.single e.1 (if e.2 then 1 else -1)) - g y := rfl

theorem sob_diffs_lift [NeZero M] (l : List (Fin d × Bool)) (f : norm_Site d M → ℝ) (n : Fin d → ℤ) :
    (l.foldr (fun e T => norm_diff e ∘ₗ T) LinearMap.id) f (sob_pi M n)
      = sob_D l.reverse (fun m => f (sob_pi M m)) n := by
  induction l generalizing n with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldr_cons, List.reverse_cons, sob_D_snoc]
    rw [LinearMap.comp_apply, sob_diff_ap, sob_d]
    rw [← ih, ← ih, sob_pi_add, sob_pi_st]

/-- The norm `Φ` in terms of the lift. -/
theorem sob_Phi_iff [NeZero M] {h R : ℝ≥0} (hh : h ≠ 0) {P : ℕ} (f : norm_Site d M → ℝ) {a : ℝ}
    (ha : 0 ≤ a) : norm_Phi h R P f ≤ a ↔ ∀ l : List (Fin d × Bool), l.length ≤ P →
      ∀ n, (R : ℝ) ^ l.length * |sob_D l (fun m => f (sob_pi M m)) n| ≤ a * h := by
  rw [norm_Phi_le_iff hh f ha]
  constructor
  · intro H l hl n
    have h1 := H l.reverse.length (by simpa using hl) l.reverse.get (sob_pi M n)
    rw [norm_diffs, List.ofFn_get, sob_diffs_lift] at h1
    simpa using h1
  · intro H q hq w x
    have h1 := H (List.ofFn w).reverse (by simpa using hq) (sob_lift x)
    rw [← sob_diffs_lift, sob_pi_lift] at h1
    simpa [norm_diffs] using h1

end lift

/-! ### Averages -/

/-- Average over `r` sites in the direction `i`. -/
noncomputable def sob_A (r : ℕ) (i : Fin d) (f : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → ℝ :=
  fun x => (r : ℝ)⁻¹ * ∑ k ∈ range r, f (x + Pi.single i (k : ℤ))

/-- Averages in the directions of a list. -/
noncomputable def sob_av (r : ℕ) : List (Fin d) → ((Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ
  | [], f => f
  | i :: m, f => sob_av r m (sob_A r i f)

theorem sob_A_comm (r : ℕ) (i j : Fin d) (f : (Fin d → ℤ) → ℝ) :
    sob_A r i (sob_A r j f) = sob_A r j (sob_A r i f) := by
  funext x
  simp only [sob_A, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [add_right_comm]

theorem sob_A_shift (r : ℕ) (i : Fin d) (f : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) :
    sob_A r i (fun x => f (x + v)) = fun x => sob_A r i f (x + v) := by
  funext x
  simp only [sob_A]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [add_right_comm]

theorem sob_A_d (r : ℕ) (i : Fin d) (e : Fin d × Bool) (f : (Fin d → ℤ) → ℝ) :
    sob_d e (sob_A r i f) = sob_A r i (sob_d e f) := by
  funext x
  have := congrFun (sob_A_shift r i f (sob_st e)) x
  simp only [sob_d]
  rw [← this]
  simp only [sob_A, sob_d, Finset.sum_sub_distrib, mul_sub]

theorem sob_av_d (r : ℕ) (m : List (Fin d)) (e : Fin d × Bool) : ∀ f : (Fin d → ℤ) → ℝ,
    sob_d e (sob_av r m f) = sob_av r m (sob_d e f) := by
  induction m with
  | nil => intro f; rfl
  | cons i m ih => intro f; simp only [sob_av, ih, sob_A_d]

theorem sob_av_shift (r : ℕ) (m : List (Fin d)) (v : Fin d → ℤ) : ∀ f : (Fin d → ℤ) → ℝ,
    sob_av r m (fun x => f (x + v)) = fun x => sob_av r m f (x + v) := by
  induction m with
  | nil => intro f; rfl
  | cons i m ih => intro f; simp only [sob_av, sob_A_shift, ih]

theorem sob_av_perm (r : ℕ) {m m' : List (Fin d)} (h : m.Perm m') : ∀ f : (Fin d → ℤ) → ℝ,
    sob_av r m f = sob_av r m' f := by
  induction h with
  | nil => intro f; rfl
  | cons i _ ih => intro f; exact ih _
  | swap i j m => intro f; simp only [sob_av, sob_A_comm r i j]
  | trans _ _ ih1 ih2 => intro f; rw [ih1, ih2]

section fam
variable {I : Type*}

/-- `sup_x ∑ᵢ |aᵢ(x)| ≤ α`. -/
def sob_B (a : I → (Fin d → ℤ) → ℝ) (α : ℝ) : Prop := ∀ x, ∑' i, ‖a i x‖ₑ ≤ ENNReal.ofReal α

theorem sob_B_lin {κ : Type*} (s : Finset κ) (v : κ → Fin d → ℤ) (c : ℝ) {a b : I → (Fin d → ℤ) → ℝ}
    {α : ℝ} (_hα : 0 ≤ α) (ha : sob_B a α) (hb : ∀ i x, |b i x| ≤ c * ∑ k ∈ s, |a i (x + v k)|)
    (hc : 0 ≤ c) : sob_B b (c * s.card * α) := by
  intro x
  calc ∑' i, ‖b i x‖ₑ ≤ ∑' i, ENNReal.ofReal c * ∑ k ∈ s, ‖a i (x + v k)‖ₑ := by
        refine tsum_le_tsum fun i => ?_
        rw [Real.eNorm_eq_ofReal_abs]
        refine (ENNReal.ofReal_le_ofReal (hb i x)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
        simp only [Real.eNorm_eq_ofReal_abs]
    _ = ENNReal.ofReal c * ∑ k ∈ s, ∑' i, ‖a i (x + v k)‖ₑ := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    _ ≤ ENNReal.ofReal c * ∑ _k ∈ s, ENNReal.ofReal α := by gcongr; exact ha _
    _ = ENNReal.ofReal (c * s.card * α) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, ENNReal.ofReal_mul hc,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem sob_B_A {r : ℕ} (hr : 0 < r) (i : Fin d) {a : I → (Fin d → ℤ) → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (ha : sob_B a α) : sob_B (fun k => sob_A r i (a k)) α := by
  have h1 := sob_B_lin (range r) (fun k => Pi.single i (k : ℤ)) (r : ℝ)⁻¹ (b := fun k => sob_A r i (a k)) hα ha
    (fun k x => by
      rw [sob_A, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (r:ℝ)⁻¹)]
      gcongr; exact Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hr' : (r : ℝ) ≠ 0 := by positivity
  rwa [card_range, inv_mul_cancel₀ hr', one_mul] at h1

theorem sob_dA_eq (r : ℕ) (e : Fin d × Bool) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    ∃ v w : Fin d → ℤ, sob_d e (sob_A r e.1 f) x = (r : ℝ)⁻¹ * (f (x + v) - f (x + w)) ∧
      (∀ g : (Fin d → ℤ) → ℝ, sob_d e (sob_A r e.1 g) x = (r : ℝ)⁻¹ * (g (x + v) - g (x + w))) := by
  obtain ⟨i, s⟩ := e
  suffices h : ∃ v w : Fin d → ℤ, ∀ g : (Fin d → ℤ) → ℝ,
      sob_d (i, s) (sob_A r i g) x = (r : ℝ)⁻¹ * (g (x + v) - g (x + w)) by
    obtain ⟨v, w, h⟩ := h; exact ⟨v, w, h f, h⟩
  cases s
  · refine ⟨Pi.single i (-1), Pi.single i ((r : ℤ) - 1), fun g => ?_⟩
    simp only [sob_d, sob_A, sob_st, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have h := Finset.sum_range_sub' (fun k : ℕ => g (x + Pi.single i ((k : ℤ) - 1))) r
    simp only [Nat.cast_zero, zero_sub] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    · rw [add_assoc, ← Pi.single_add]; congr 2
    · congr 2; push_cast; ring
  · refine ⟨Pi.single i (r : ℤ), Pi.single i 0, fun g => ?_⟩
    simp only [sob_d, sob_A, sob_st, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have h := Finset.sum_range_sub (fun k : ℕ => g (x + Pi.single i (k : ℤ))) r
    simp only [Nat.cast_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    rw [add_assoc, ← Pi.single_add]; congr 2; simp; ring

theorem sob_B_dA {r : ℕ} (hr : 0 < r) (e : Fin d × Bool) {a : I → (Fin d → ℤ) → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (ha : sob_B a α) : sob_B (fun k => sob_d e (sob_A r e.1 (a k))) (2 / r * α) := by
  intro x
  obtain ⟨v, w, -, h⟩ := sob_dA_eq r e (fun _ => 0) x
  have h1 : ∀ k, ‖sob_d e (sob_A r e.1 (a k)) x‖ₑ
      ≤ ENNReal.ofReal (r : ℝ)⁻¹ * (‖a k (x + v)‖ₑ + ‖a k (x + w)‖ₑ) := fun k => by
    rw [h, eNorm_mul, Real.eNorm_eq_ofReal (by positivity : (0:ℝ) ≤ (r:ℝ)⁻¹)]
    gcongr; exact eNorm_sub_le
  refine (tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_add]
  calc _ ≤ ENNReal.ofReal (r : ℝ)⁻¹ * (ENNReal.ofReal α + ENNReal.ofReal α) := by
        gcongr <;> exact ha _
    _ = _ := by
        rw [← ENNReal.ofReal_add hα hα, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem sob_B_av {r : ℕ} (hr : 0 < r) (m : List (Fin d)) : ∀ {a : I → (Fin d → ℤ) → ℝ} {α : ℝ},
    0 ≤ α → sob_B a α → sob_B (fun k => sob_av r m (a k)) α := by
  induction m with
  | nil => intro a α _ h; exact h
  | cons i m ih => intro a α hα h; exact ih hα (sob_B_A hr i hα h)

theorem sob_B_Dav {r : ℕ} (hr : 0 < r) (u : List (Fin d × Bool)) : ∀ (m : List (Fin d))
    (_ : ∀ i, u.length ≤ m.count i) {a : I → (Fin d → ℤ) → ℝ} {α : ℝ}, 0 ≤ α → sob_B a α →
    sob_B (fun k => sob_D u (sob_av r m (a k))) ((2 / r) ^ u.length * α) := by
  induction u with
  | nil => intro m _ a α hα h; simpa [sob_D] using sob_B_av hr m hα h
  | cons e u ih =>
    intro m hm a α hα h
    have hc := hm e.1
    rw [List.length_cons] at hc
    have hmem : e.1 ∈ m := List.count_pos_iff.1 (by omega)
    have hp := List.perm_cons_erase hmem
    have h1 := ih (m.erase e.1) (fun i => by
      have h2 := hm i
      rw [List.length_cons] at h2
      by_cases hi : i = e.1
      · subst hi; rw [List.count_erase_self]; omega
      · rw [List.count_erase_of_ne hi]; omega) (by positivity) (sob_B_dA hr e hα h)
    have h3 : (fun k => sob_D (e :: u) (sob_av r m (a k)))
        = fun k => sob_D u (sob_av r (m.erase e.1) (sob_d e (sob_A r e.1 (a k)))) := by
      funext k
      rw [sob_D, sob_av_perm r hp, sob_av, sob_av_d]
    rw [h3]
    convert h1 using 1
    rw [List.length_cons]; ring

/-! ### The mollifier -/

/-- All directions, `P + 1` times. -/
def sob_dirs (d P : ℕ) : List (Fin d) := (List.replicate (P + 1) (List.finRange d)).flatten

theorem sob_dirs_count (P : ℕ) (i : Fin d) : (sob_dirs d P).count i = P + 1 := by
  rw [sob_dirs, List.count_flatten, List.map_replicate, List.sum_replicate,
    List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
  simp

/-- The mollifier on the scale `R`. -/
noncomputable def sob_T (R P : ℕ) (f : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → ℝ :=
  sob_av (R / (P + 1) + 1) (sob_dirs d P) f

/-- The unit of the differences. -/
noncomputable def sob_eps (R P : ℕ) : ℝ := 2 * (P + 1) / R

theorem sob_T_bound {R : ℕ} (hR : 0 < R) (P : ℕ) {a : I → (Fin d → ℤ) → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (ha : sob_B a α) (u : List (Fin d × Bool)) (hu : u.length ≤ P) :
    sob_B (fun k => sob_D u (sob_T R P (a k))) (α * sob_eps R P ^ u.length) := by
  intro x
  refine (sob_B_Dav (Nat.succ_pos _) u _ (fun i => by rw [sob_dirs_count]; omega) hα ha x).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm]
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : (R : ℝ) ≤ (P + 1) * ((R / (P + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ R (Nat.succ_pos P)).le
  have h2 : (2 : ℝ) / ((R / (P + 1) + 1 : ℕ) : ℝ) ≤ sob_eps R P := by
    rw [sob_eps, div_le_div_iff₀ (by positivity) hR']; nlinarith
  gcongr

theorem sob_av_local (r : ℕ) (hr : 0 < r) (m : List (Fin d)) : ∀ (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) (c : ℝ),
    (∀ v : Fin d → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ (m.count i * (r - 1) : ℕ)) → f (x + v) = c) →
      sob_av r m f x = c := by
  induction m with
  | nil =>
    intro f x c h
    simpa [sob_av] using h 0 (fun i => by simp)
  | cons j m ih =>
    intro f x c h
    refine ih _ x c fun v hv => ?_
    have h1 : ∀ k ∈ range r, f (x + v + Pi.single j (k : ℤ)) = c := fun k hk => by
      rw [add_assoc]
      refine h _ fun i => ?_
      have h2 := hv i
      have h3 : k ≤ r - 1 := by have := Finset.mem_range.1 hk; omega
      by_cases hi : i = j
      · subst hi
        rw [List.count_cons_self, Pi.add_apply, Pi.single_eq_same, Nat.succ_mul]
        push_cast at h2 ⊢
        constructor <;> [linarith [h2.1, Int.natCast_nonneg k]; skip]
        have h4 : (k : ℤ) ≤ ((r - 1 : ℕ) : ℤ) := by exact_mod_cast h3
        linarith [h2.2]
      · rw [List.count_cons_of_ne (Ne.symm hi), Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
        exact h2
    rw [sob_A, Finset.sum_congr rfl h1, Finset.sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]

/-- `T f (x)` depends on the values of `f` at `x + [0,R]^d` only, and `T` preserves constants. -/
theorem sob_T_local (R P : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) (c : ℝ)
    (h : ∀ v : Fin d → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ (R : ℤ)) → f (x + v) = c) : sob_T R P f x = c := by
  refine sob_av_local _ (Nat.succ_pos _) _ f x c fun v hv => h v fun i => ⟨(hv i).1, (hv i).2.trans ?_⟩
  rw [sob_dirs_count, Nat.succ_sub_one]
  exact_mod_cast Nat.mul_div_le R (P + 1)

theorem sob_T_shift (R P : ℕ) (f : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) :
    sob_T R P (fun x => f (x + v)) = fun x => sob_T R P f (x + v) := sob_av_shift _ _ _ _

theorem sob_av_sum (r : ℕ) (m : List (Fin d)) {κ : Type*} (s : Finset κ) :
    ∀ a : κ → (Fin d → ℤ) → ℝ, sob_av r m (fun x => ∑ k ∈ s, a k x) = fun x => ∑ k ∈ s, sob_av r m (a k) x := by
  induction m with
  | nil => intro a; rfl
  | cons i m ih =>
    intro a
    have : sob_A r i (fun x => ∑ k ∈ s, a k x) = fun x => ∑ k ∈ s, sob_A r i (a k) x := by
      funext x
      simp only [sob_A, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    simp only [sob_av, this, ih]

/-! ### The Leibniz rule for families -/

theorem sob_prod {ε : ℝ} (hε : 0 ≤ ε) (Z : I → ℕ → Set (Fin d → ℤ))
    (hZ1 : ∀ i m x, x ∈ Z i m → x ∈ Z i (m + 1))
    (hZ2 : ∀ i m x (e : Fin d × Bool), x ∈ Z i m → x + sob_st e ∈ Z i (m + 1))
    (hZ3 : ∀ i m x (e : Fin d × Bool), x + sob_st e ∈ Z i m → x ∈ Z i (m + 1))
    (u : List (Fin d × Bool)) : ∀ (m : ℕ) (a g : I → (Fin d → ℤ) → ℝ) (α γ : ℝ), 0 ≤ α → 0 ≤ γ →
    (∀ i x, a i x ≠ 0 → x ∈ Z i m) →
    (∀ v : List (Fin d × Bool), v.length ≤ u.length → sob_B (fun i => sob_D v (a i)) (α * ε ^ v.length)) →
    (∀ v : List (Fin d × Bool), v.length ≤ u.length → ∀ i, ∀ x ∈ Z i (m + 2 * u.length),
      |sob_D v (g i) x| ≤ γ * ε ^ v.length) →
    sob_B (fun i => sob_D u fun x => a i x * g i x) (α * γ * (2 * ε) ^ u.length) := by
  have hZm : ∀ i m m', m ≤ m' → ∀ x, x ∈ Z i m → x ∈ Z i m' := fun i m m' h => by
    induction h with
    | refl => exact fun x hx => hx
    | step _ ih => exact fun x hx => hZ1 _ _ _ (ih x hx)
  induction u with
  | nil =>
    intro m a g α γ hα hγ hs ha hg x
    simp only [sob_D, List.length_nil, pow_zero, mul_one]
    have h1 := ha [] le_rfl x
    simp only [sob_D, List.length_nil, pow_zero, mul_one] at h1
    calc ∑' i, ‖a i x * g i x‖ₑ ≤ ∑' i, ‖a i x‖ₑ * ENNReal.ofReal γ := by
          refine tsum_le_tsum fun i => ?_
          by_cases h0 : a i x = 0
          · simp [h0]
          have h2 := hg [] le_rfl i x (by simpa using hs i x h0)
          simp only [sob_D, List.length_nil, pow_zero, mul_one] at h2
          rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (g i x)]
          gcongr
      _ ≤ ENNReal.ofReal α * ENNReal.ofReal γ := by rw [ENNReal.tsum_mul_right]; gcongr
      _ = _ := (ENNReal.ofReal_mul hα).symm
  | cons e u ih =>
    intro m a g α γ hα hγ hs ha hg x
    have e1 : ∀ i, sob_D (e :: u) (fun x => a i x * g i x) x
        = sob_D u (fun x => sob_d e (a i) x * g i (x + sob_st e)) x
          + sob_D u (fun x => a i x * sob_d e (g i) x) x := fun i => by
      rw [sob_D, ← congrFun (sob_D_add u _ _) x]
      congr 1
      funext y
      simp only [sob_d]; ring
    have h1 := ih (m + 1) (fun i => sob_d e (a i)) (fun i x => g i (x + sob_st e)) (α * ε) γ
      (by positivity) hγ (fun i x hx => by
        by_cases h0 : a i x = 0
        · refine hZ3 _ _ _ e (hs i _ fun h2 => hx ?_)
          rw [sob_d, h0, h2, sub_zero]
        · exact hZ1 _ _ _ (hs i x h0))
      (fun v hv => by
        have := ha (e :: v) (by simpa using hv)
        rw [List.length_cons] at this
        rw [show α * ε * ε ^ v.length = α * ε ^ (v.length + 1) by ring]
        exact this)
      (fun v hv i x hx => by
        rw [sob_D_shift]
        refine hg v (by rw [List.length_cons]; omega) i _ ?_
        refine hZm i _ _ ?_ _ (hZ2 _ _ _ e hx)
        rw [List.length_cons]; omega) x
    have h2 := ih m a (fun i => sob_d e (g i)) α (γ * ε) hα (by positivity) hs
      (fun v hv => ha v (by rw [List.length_cons]; omega))
      (fun v hv i x hx => by
        have := hg (e :: v) (by simpa using hv) i x (hZm i _ _ (by rw [List.length_cons]; omega) _ hx)
        rw [sob_D, List.length_cons] at this
        exact this.trans (le_of_eq (by ring))) x
    calc ∑' i, ‖sob_D (e :: u) (fun x => a i x * g i x) x‖ₑ
        ≤ ∑' i, (‖sob_D u (fun x => sob_d e (a i) x * g i (x + sob_st e)) x‖ₑ
          + ‖sob_D u (fun x => a i x * sob_d e (g i) x) x‖ₑ) :=
          tsum_le_tsum fun i => by rw [e1]; exact eNorm_add_le _ _
      _ ≤ ENNReal.ofReal (α * ε * γ * (2 * ε) ^ u.length)
          + ENNReal.ofReal (α * (γ * ε) * (2 * ε) ^ u.length) := by
          rw [tsum_add]; exact add_le_add h1 h2
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), List.length_cons]
          congr 1; ring

end fam

/-! ### From `ℤ^d` to the torus -/

section torus
variable {M : ℕ} [NeZero M]

omit [NeZero M] in
/-- Differences of a locally finite sum. -/
theorem sob_D_tsum {I : Type*} (u : List (Fin d × Bool)) : ∀ F : I → (Fin d → ℤ) → ℝ,
    (∀ x, (Function.support fun i => F i x).Finite) → ∀ x,
    Summable (fun i => sob_D u (F i) x) ∧
      sob_D u (fun x => ∑' i, F i x) x = ∑' i, sob_D u (F i) x := by
  induction u with
  | nil => intro F hF x; exact ⟨summable_of_hasFiniteSupport (hF x), rfl⟩
  | cons e u ih =>
    intro F hF x
    have h1 := ih (fun i => sob_d e (F i)) (fun y => ((hF (y + sob_st e)).union (hF y)).subset
      fun i hi => by
        by_contra hc
        simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
        exact hi (by simp only [sob_d]; rw [hc.1, hc.2, sub_zero])) x
    refine ⟨h1.1, ?_⟩
    rw [sob_D, show sob_d e (fun x => ∑' i, F i x) = fun x => ∑' i, sob_d e (F i) x from ?_, h1.2]
    · rfl
    · funext y
      simp only [sob_d]
      exact ((summable_of_hasFiniteSupport (hF _)).tsum_sub (summable_of_hasFiniteSupport (hF _))).symm

theorem sob_eps_nonneg (R P : ℕ) : 0 ≤ sob_eps R P := by unfold sob_eps; positivity

/-- The constant of the extension lemmas. -/
noncomputable def sob_C (P : ℕ) : ℝ := (4 * (P + 1)) ^ P

theorem sob_C_pos (P : ℕ) : 0 < sob_C P := by unfold sob_C; positivity

theorem sob_pow_le {R P q : ℕ} (hR : 0 < R) (hq : q ≤ P) :
    (R : ℝ) ^ q * (2 * sob_eps R P) ^ q ≤ sob_C P := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  rw [← mul_pow, show (R : ℝ) * (2 * sob_eps R P) = 4 * (P + 1) by unfold sob_eps; field_simp; norm_num, sob_C]
  exact pow_le_pow_right₀ (by have : (0:ℝ) ≤ P := by positivity
                              linarith) hq

theorem sob_inv_le {R : ℕ} (hR : 0 < R) (P q : ℕ) : ((R : ℝ) ^ q)⁻¹ ≤ sob_eps R P ^ q := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  rw [← inv_pow, sob_eps, div_eq_mul_inv]
  refine pow_le_pow_left₀ (by positivity) ?_ q
  have : (0:ℝ) ≤ P := by positivity
  exact le_mul_of_one_le_left (by positivity) (by linarith)

/-- **Extension.** The cube `∏ [aᵢ, aᵢ + s)` has a margin `R` on the torus. A function `e` on `ℤ^d` with
bounds of its differences near the cube agrees on the cube with a function on the torus, which vanishes away from the
cube. -/
theorem sob_ext_supp {R : ℕ} (hR : 0 < R) (P : ℕ) (a : Fin d → ℤ) (s : ℕ) (hM : s + R ≤ M)
    (e : (Fin d → ℤ) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (he : ∀ v : List (Fin d × Bool), v.length ≤ P → ∀ x : Fin d → ℤ,
      (∀ i, a i - (R + 2 * P : ℕ) ≤ x i ∧ x i ≤ a i + (s + R + 2 * P : ℕ)) →
        |sob_D v e x| ≤ γ * ((R : ℝ) ^ v.length)⁻¹) :
    ∃ E : norm_Site d M → ℝ, (∀ x : Fin d → ℤ, (∀ i, a i ≤ x i ∧ x i < a i + s) → E (sob_pi M x) = e x) ∧
      (∀ h : ℝ≥0, h ≠ 0 → norm_Phi h R P E ≤ sob_C P * γ / h) ∧
      ∀ x, E x ≠ 0 → ∃ n : Fin d → ℤ, (∀ i, a i - R ≤ n i ∧ n i < a i + (s + R : ℕ)) ∧ sob_pi M n = x := by
  classical
  have hM0 : 0 < M := NeZero.pos M
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM0
  have hMz' : ((s : ℤ) + R) ≤ M := by exact_mod_cast hM
  set box : Set (Fin d → ℤ) := {x | ∀ i, a i ≤ x i ∧ x i < a i + (s + R : ℕ)} with hbox
  set ind : (Fin d → ℤ) → ℝ := fun x => if x ∈ box then 1 else 0 with hind
  set χ := sob_T R P ind with hχ
  -- support of the cutoff
  have hsup : ∀ x, χ x ≠ 0 → ∀ i, a i - R ≤ x i ∧ x i < a i + (s + R : ℕ) := by
    intro x hx
    by_contra hc
    refine hx (sob_T_local R P ind x 0 fun v hv => ?_)
    simp only [hind]
    rw [ite_eq_right]
    intro hb
    exact hc fun i => by
      have h1 := hb i; have h2 := hv i
      rw [Pi.add_apply] at h1
      constructor <;> omega
  have hone : ∀ x : Fin d → ℤ, (∀ i, a i ≤ x i ∧ x i < a i + s) → χ x = 1 := by
    intro x hx
    refine sob_T_local R P ind x 1 fun v hv => ?_
    simp only [hind]
    rw [ite_eq_left]
    intro i
    have h1 := hx i; have h2 := hv i
    rw [Pi.add_apply]
    push_cast
    constructor <;> omega
  -- the families
  set c : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k x => ind (x + (M : ℤ) • k) with hc
  set g : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k x => e (x + (M : ℤ) • k) with hg
  have hT : ∀ k, sob_T R P (c k) = fun x => χ (x + (M : ℤ) • k) := fun k => sob_T_shift R P ind _
  have hB : sob_B c 1 := by
    intro x
    by_cases hex : ∃ k, x + (M : ℤ) • k ∈ box
    · obtain ⟨k, hk⟩ := hex
      rw [tsum_eq_single k]
      · simp only [hc, hind]
        rw [ite_eq_left hk]; simp
      · intro k' hk'
        simp only [hc, hind]
        rw [ite_eq_right]
        · simp
        intro hb
        refine hk' (funext fun i => ?_)
        have h1 := hk i; have h2 := hb i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
        push_cast at h1 h2
        have h3 : (M : ℤ) * (k' i - k i) < M * 1 := by nlinarith
        have h4 : (M : ℤ) * (-1) < M * (k' i - k i) := by nlinarith
        have h5 := lt_of_mul_lt_mul_left h3 hMz.le
        have h6 := lt_of_mul_lt_mul_left h4 hMz.le
        omega
    · push Not at hex
      have : ∀ k, ‖c k x‖ₑ = 0 := fun k => by
        simp only [hc, hind]
        rw [ite_eq_right (hex k)]; simp
      simp [this]
  set F : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k x => sob_T R P (c k) x * g k x with hF
  have hFx : ∀ k x, F k x = χ (x + (M : ℤ) • k) * e (x + (M : ℤ) • k) := fun k x => by
    simp only [hF, hT, hg]
  have hfin : ∀ x, (Function.support fun k => F k x).Finite := by
    intro x
    refine Set.Finite.of_finite_image (f := fun k => x + (M : ℤ) • k)
      ((Set.finite_Icc (fun i => a i - R) (fun i => a i + (s + R : ℕ))).subset ?_) ?_
    · rintro _ ⟨k, hk, rfl⟩
      have := hsup _ (left_ne_zero_of_mul (by rw [← hFx]; exact hk))
      exact ⟨fun i => (this i).1, fun i => (this i).2.le⟩
    · intro k _ k' _ h
      have h1 := add_left_cancel h
      funext i
      have := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hMz.ne' this
  have hper : ∀ n, ∑' k, F k (sob_lift (sob_pi M n)) = ∑' k, F k n := by
    intro n
    obtain ⟨k₀, hk₀⟩ := sob_pi_eq_iff.1 (sob_pi_lift (sob_pi M n))
    rw [← (Equiv.addLeft k₀).tsum_eq (fun k => F k n)]
    refine tsum_congr fun k => ?_
    rw [hFx, hFx, Equiv.coe_addLeft, smul_add, ← add_assoc, ← hk₀]
  refine ⟨fun x => ∑' k, F k (sob_lift x), ?_, ?_, ?_⟩
  · intro x hx
    simp only [hper]
    rw [tsum_eq_single 0]
    · rw [hFx, smul_zero, add_zero, hone x hx, one_mul]
    · intro k hk
      by_contra h0
      have h1 := hsup _ (left_ne_zero_of_mul (by rw [← hFx]; exact h0))
      refine hk (funext fun i => ?_)
      have h2 := h1 i; have h3 := hx i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
      push_cast at h2
      have h4 : (M : ℤ) * k i < M * 1 := by nlinarith
      have h5 : (M : ℤ) * (-1) < M * k i := by nlinarith
      have h6 := lt_of_mul_lt_mul_left h4 hMz.le
      have h7 := lt_of_mul_lt_mul_left h5 hMz.le
      simp only [Pi.zero_apply]; omega
  · intro h hh
    have hh' : (0 : ℝ) < h := by positivity
    have hC := sob_C_pos P
    refine (sob_Phi_iff hh _ (by positivity)).2 fun l hl n => ?_
    simp only [hper]
    rw [(sob_D_tsum l F hfin n).2]
    have h1 := sob_prod (sob_eps_nonneg R P)
      (fun k m => {x | ∀ i, a i - (R + m : ℕ) ≤ (x + (M : ℤ) • k) i ∧ (x + (M : ℤ) • k) i ≤ a i + (s + R + m : ℕ)})
      (fun k m x hx i => by have := hx i; push_cast at this ⊢; constructor <;> omega)
      (fun k m x e hx i => by
        have := hx i
        have h2 : -1 ≤ sob_st e i ∧ sob_st e i ≤ 1 := by
          simp only [sob_st, Pi.single_apply]; split_ifs <;> simp
        rw [add_right_comm, Pi.add_apply]
        push_cast at this ⊢; constructor <;> omega)
      (fun k m x e hx i => by
        have := hx i
        have h2 : -1 ≤ sob_st e i ∧ sob_st e i ≤ 1 := by
          simp only [sob_st, Pi.single_apply]; split_ifs <;> simp
        rw [add_right_comm, Pi.add_apply] at this
        push_cast at this ⊢; constructor <;> omega)
      l 0 (fun k => sob_T R P (c k)) g 1 γ zero_le_one hγ
      (fun k x hx i => by
        rw [hT] at hx
        have := hsup _ hx i
        push_cast at this ⊢; constructor <;> omega)
      (fun v hv => sob_T_bound hR P zero_le_one hB v (hv.trans hl))
      (fun v hv k x hx => by
        rw [hg, sob_D_shift]
        refine (he v (hv.trans hl) _ fun i => ?_).trans ?_
        · have := hx i
          push_cast at this ⊢; constructor <;> omega
        · gcongr; exact sob_inv_le hR P _) n
    have h2 : |∑' k, sob_D l (F k) n| ≤ 1 * γ * (2 * sob_eps R P) ^ l.length := by
      have h3 := (eNorm_tsum_le_tsum_eNorm (f := fun k => sob_D l (F k) n)).trans h1
      rw [Real.eNorm_eq_ofReal_abs] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (by have := sob_eps_nonneg R P; positivity)).1 h3
    calc (R : ℝ) ^ l.length * |∑' k, sob_D l (F k) n|
        ≤ (R : ℝ) ^ l.length * (1 * γ * (2 * sob_eps R P) ^ l.length) := by gcongr
      _ = γ * ((R : ℝ) ^ l.length * (2 * sob_eps R P) ^ l.length) := by ring
      _ ≤ γ * sob_C P := by gcongr; exact sob_pow_le hR hl
      _ = _ := by field_simp
  · intro x hx
    obtain ⟨k, hk⟩ : ∃ k, F k (sob_lift x) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (by simp [hc])
    refine ⟨sob_lift x + (M : ℤ) • k, hsup _ (left_ne_zero_of_mul (by rw [← hFx]; exact hk)), ?_⟩
    rw [sob_pi_eq_iff.2 ⟨k, rfl⟩, sob_pi_lift]

theorem sob_ext {R : ℕ} (hR : 0 < R) (P : ℕ) (a : Fin d → ℤ) (s : ℕ) (hM : s + R ≤ M)
    (e : (Fin d → ℤ) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (he : ∀ v : List (Fin d × Bool), v.length ≤ P → ∀ x : Fin d → ℤ,
      (∀ i, a i - (R + 2 * P : ℕ) ≤ x i ∧ x i ≤ a i + (s + R + 2 * P : ℕ)) →
        |sob_D v e x| ≤ γ * ((R : ℝ) ^ v.length)⁻¹) :
    ∃ E : norm_Site d M → ℝ, (∀ x : Fin d → ℤ, (∀ i, a i ≤ x i ∧ x i < a i + s) → E (sob_pi M x) = e x) ∧
      ∀ h : ℝ≥0, h ≠ 0 → norm_Phi h R P E ≤ sob_C P * γ / h := by
  obtain ⟨E, h1, h2, -⟩ := sob_ext_supp hR P a s hM e hγ he
  exact ⟨E, h1, h2⟩

/-- **Gluing.** `G i` are functions on the torus with norm at most `γ`. There is a function `E` with norm at most
`C γ` that has the value `c` at every site `x` at which all `G i` with `i - x ∈ [0,R]^d` have the value `c`. -/
theorem sob_glue {R : ℕ} (hR : 0 < R) (P : ℕ) (G : norm_Site d M → norm_Site d M → ℝ) {h : ℝ≥0} (hh : h ≠ 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (hG : ∀ i, norm_Phi h R P (G i) ≤ γ) :
    ∃ E : norm_Site d M → ℝ, norm_Phi h R P E ≤ sob_C P * γ ∧ ∀ (x : norm_Site d M) (c : ℝ),
      (∀ v : Fin d → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ (R : ℤ)) → G (x + sob_pi M v) x = c) → E x = c := by
  classical
  have hh' : (0 : ℝ) < h := by positivity
  set a : norm_Site d M → (Fin d → ℤ) → ℝ := fun i n => if sob_pi M n = i then 1 else 0 with ha
  have hB : sob_B a 1 := by
    intro x
    rw [tsum_eq_single (sob_pi M x)]
    · simp [ha]
    · intro i hi; simp [ha, Ne.symm hi]
  have hper : ∀ i n, sob_T R P (a i) (sob_lift (sob_pi M n)) = sob_T R P (a i) n := by
    intro i n
    obtain ⟨k₀, hk₀⟩ := sob_pi_eq_iff.1 (sob_pi_lift (sob_pi M n))
    rw [hk₀, ← congrFun (sob_T_shift R P (a i) _) n]
    congr 1
    funext y
    simp only [ha]
    rw [sob_pi_eq_iff.2 ⟨k₀, rfl⟩]
  refine ⟨fun x => ∑ i, sob_T R P (a i) (sob_lift x) * G i x, ?_, ?_⟩
  · have hC := sob_C_pos P
    refine (sob_Phi_iff hh _ (by positivity)).2 fun l hl n => ?_
    simp only [hper]
    have h1 := sob_prod (sob_eps_nonneg R P) (fun _ _ => Set.univ) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) l 0 (fun i => sob_T R P (a i))
      (fun i n => G i (sob_pi M n)) 1 (γ * h) zero_le_one (by positivity) (fun _ _ _ => trivial)
      (fun v hv => sob_T_bound hR P zero_le_one hB v (hv.trans hl))
      (fun v hv i x _ => by
        have h2 := (sob_Phi_iff hh (G i) hγ).1 (hG i) v (hv.trans hl) x
        have hR' : (0 : ℝ) < (R : ℝ) ^ v.length := by positivity
        rw [← le_div_iff₀' (by exact_mod_cast hR')] at h2
        refine h2.trans ?_
        rw [div_eq_mul_inv]
        gcongr
        simpa using sob_inv_le hR P v.length) n
    have h4 := (sob_D_tsum l (fun i n => sob_T R P (a i) n * G i (sob_pi M n))
      (fun x => Set.toFinite _) n).2
    simp only [tsum_fintype] at h4
    rw [h4]
    have h2 : |∑ i, sob_D l (fun n => sob_T R P (a i) n * G i (sob_pi M n)) n|
        ≤ 1 * (γ * h) * (2 * sob_eps R P) ^ l.length := by
      have h3 := (eNorm_tsum_le_tsum_eNorm
        (f := fun i => sob_D l (fun n => sob_T R P (a i) n * G i (sob_pi M n)) n)).trans h1
      rw [tsum_fintype, Real.eNorm_eq_ofReal_abs] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (by have := sob_eps_nonneg R P; positivity)).1 h3
    rw [NNReal.coe_natCast]
    calc _ ≤ (R : ℝ) ^ l.length * (1 * (γ * h) * (2 * sob_eps R P) ^ l.length) := by gcongr
      _ = γ * h * ((R : ℝ) ^ l.length * (2 * sob_eps R P) ^ l.length) := by ring
      _ ≤ γ * h * sob_C P := by gcongr; exact sob_pow_le hR hl
      _ = _ := by ring
  · intro x c hc
    have h1 : ∀ i, sob_T R P (a i) (sob_lift x) * G i x = sob_T R P (a i) (sob_lift x) * c := by
      intro i
      by_cases h0 : ∃ v : Fin d → ℤ, (∀ j, 0 ≤ v j ∧ v j ≤ (R : ℤ)) ∧ x + sob_pi M v = i
      · obtain ⟨v, hv, rfl⟩ := h0
        rw [hc v hv]
      · rw [sob_T_local R P (a i) (sob_lift x) 0, zero_mul, zero_mul]
        intro v hv
        simp only [ha]
        rw [ite_eq_right]
        intro h2
        rw [sob_pi_add, sob_pi_lift] at h2
        exact h0 ⟨v, hv, h2⟩
    simp only
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul]
    have h2 := congrFun (sob_av_sum (R / (P + 1) + 1) (sob_dirs d P) univ a) (sob_lift x)
    have h3 : sob_T R P (fun n => ∑ i, a i n) (sob_lift x) = 1 :=
      sob_T_local R P _ _ 1 fun v _ => by simp [ha]
    rw [sob_T, h2] at h3
    simp only [sob_T]
    rw [h3, one_mul]

end torus

end Rg
