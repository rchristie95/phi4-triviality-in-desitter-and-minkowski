import FixedCoupling.RgMom3

/-!
`notes/t3_covariance.md`, tools for Lemma 3: the family `Aζ` of the scaled differences, its covariance, and the
two counts of the proof (a site is in at most `(65+2P)⁴` of the sets `b*`; a row has few entries).

* `mom_grid R`: the corners of the blocks of side `R`.
* `mom_overlap`: the count of the `b*`. The text has `(65+2p)⁴`, as here.
* `mom_DD`: `E D^w ζ(x) D^w' ζ(x')`, and `mom_DD_ker`: for a covariance `G(y - x)` this is a difference of `G`.
* `mom_moment`: exponential moments of `∑_(b ∈ X) ∑_q R^(2q) ∑_(x ∈ b*) |D^q ζ(x)|²` for any centred Gaussian field
  whose scaled covariances `R^(q+q') E D^q ζ(x) D^q' ζ(x')` are at most `ε`, and zero unless `x'` is in a set
  `near x` of at most `n₀` sites.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Rg

/-! ### Counting -/

section count
variable {M : ℕ} [NeZero M]

lemma mom_box_card {d : ℕ} (z : norm_Site d M) (a : ℤ) (m : ℕ) : (mom_box z a (a + m)).card ≤ m ^ d := by
  classical
  have h : mom_box z a (a + m) ⊆
      (Fintype.piFinset fun _ : Fin d => Finset.Ico a (a + m)).image fun k => z + mom_pr M k := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := mom_mem_box.1 hx
    exact Finset.mem_image.2 ⟨k, Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 (hk i), rfl⟩
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans (le_of_eq ?_))
  simp [Fintype.card_piFinset]

/-- The corners of the blocks of side `R`. -/
def mom_grid (R : ℕ) : Set (norm_Site 4 M) := {z | ∀ i, ∃ m : ℤ, z i = ((R * m : ℤ) : ZMod M)}

lemma mom_star_card (P R : ℕ) (b : norm_Site 4 M) : (mom_star P R b).card ≤ ((65 + 2 * P) * R) ^ 4 := by
  have := mom_box_card (M := M) b (-(32 + P) * R) ((65 + 2 * P) * R)
  rw [mom_star]
  convert this using 3
  push_cast; ring

/-- A site is in at most `(65+2P)⁴` of the sets `b*`. -/
lemma mom_overlap {P R : ℕ} (hR : 0 < R) (hRM : R ∣ M) (X : Finset (norm_Site 4 M))
    (hX : ↑X ⊆ (mom_grid R : Set (norm_Site 4 M))) (x : norm_Site 4 M) :
    (X.filter fun b => x ∈ mom_star P R b).card ≤ (65 + 2 * P) ^ 4 := by
  classical
  have hR' : (0:ℤ) < R := by exact_mod_cast hR
  have h1 : ∀ b ∈ X.filter fun b => x ∈ mom_star P R b, ∃ k : Fin 4 → ℤ,
      (∀ i, -(32 + P) * (R:ℤ) ≤ k i ∧ k i < (33 + P) * R) ∧ x = b + mom_pr M k := fun b hb =>
    mom_mem_box.1 (Finset.mem_filter.1 hb).2
  choose! k hk hx using h1
  have h2 := Finset.card_le_card_of_injOn (s := X.filter fun b => x ∈ mom_star P R b)
    (t := Fintype.piFinset fun _ : Fin 4 => Finset.Ico (0:ℤ) (65 + 2 * P))
    (fun b i => (k b i + (32 + P) * R) / R) (fun b hb => by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ⟨?_, ?_⟩
      · refine Int.ediv_nonneg ?_ hR'.le
        linarith [(hk b hb i).1]
      · rw [Int.ediv_lt_iff_lt_mul hR']
        linarith [(hk b hb i).2]) (fun b hb b' hb' heq => by
      have e1 : b + mom_pr M (k b) = b' + mom_pr M (k b') := (hx b hb).symm.trans (hx b' hb')
      have e2 : ∀ i, k b i = k b' i := fun i => by
        obtain ⟨m, hm⟩ := hX (Finset.mem_filter.1 hb).1 i
        obtain ⟨m', hm'⟩ := hX (Finset.mem_filter.1 hb').1 i
        have e3 := congrFun e1 i
        rw [Pi.add_apply, Pi.add_apply, mom_pr_apply, mom_pr_apply, hm, hm', ← Int.cast_add, ← Int.cast_add,
          ZMod.intCast_eq_intCast_iff_dvd_sub] at e3
        have h3 : (R:ℤ) ∣ (R * m' + k b' i - (R * m + k b i)) := (Int.natCast_dvd_natCast.2 hRM).trans e3
        have h4 : (R:ℤ) ∣ k b' i - k b i := by
          have : k b' i - k b i = (R * m' + k b' i - (R * m + k b i)) - R * (m' - m) := by ring
          rw [this]; exact dvd_sub h3 (dvd_mul_right _ _)
        obtain ⟨c, hc⟩ := h4
        have h5 : (k b i + (32 + P) * R) / R = (k b' i + (32 + P) * R) / R := congrFun heq i
        have h6 : k b' i + (32 + P) * R = k b i + (32 + P) * R + R * c := by rw [← hc]; ring
        rw [h6, Int.add_mul_ediv_left _ _ hR'.ne'] at h5
        have : c = 0 := by omega
        rw [this, mul_zero] at hc; omega
      have e4 : k b = k b' := funext e2
      rw [e4] at e1
      exact add_right_cancel e1)
  refine h2.trans (le_of_eq ?_)
  simp only [Fintype.card_piFinset, Int.card_Ico, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1

end count

/-! ### Differences of the covariance -/

section DD
variable {d M : ℕ} [NeZero M]

lemma mom_lin (F : (norm_Site d M → ℝ) →ₗ[ℝ] (norm_Site d M → ℝ)) (g : norm_Site d M → ℝ)
    (x : norm_Site d M) : F g x = ∑ v, F (Pi.single v 1) x * g v := by
  have h : g = ∑ v, g v • (Pi.single v (1:ℝ) : norm_Site d M → ℝ) := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp
  conv_lhs => rw [h]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun v _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `E D^l ζ(x) D^l' ζ(x')` for a field with covariance `S`. -/
noncomputable def mom_DD (S : Matrix (norm_Site d M) (norm_Site d M) ℝ) (l l' : List (Fin d × Bool))
    (x x' : norm_Site d M) : ℝ := mom_D l (fun v => mom_D l' (S v) x') x

lemma mom_DD_eq (S : Matrix (norm_Site d M) (norm_Site d M) ℝ) (l l' : List (Fin d × Bool))
    (x x' : norm_Site d M) : mom_DD S l l' x x' =
      ∑ v', (∑ v, mom_D l (Pi.single v 1) x * S v v') * mom_D l' (Pi.single v' 1) x' := by
  rw [mom_DD, mom_lin]
  simp only [mom_lin (mom_D l') (S _), Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by ring

lemma mom_diffs_append {G : Type*} [Add G] (as bs : List G) (g : G → ℝ) :
    cov_diffs (as ++ bs) g = cov_diffs as (cov_diffs bs g) := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.cons_append, cov_diffs, ih, cov_diffs]

omit [NeZero M] in
lemma mom_ker_right (G : norm_Site d M → ℝ) (l : List (Fin d × Bool)) (v x : norm_Site d M) :
    mom_D l (fun y => G (y - v)) x = cov_diffs ((l.map mom_st).map (mom_pr M)) G (x - v) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    rw [mom_D_cons, mom_diff_apply, ih, ih, List.map_cons, List.map_cons, cov_diffs, cov_diff,
      add_sub_right_comm]

omit [NeZero M] in
lemma mom_ker_left (G : norm_Site d M → ℝ) (l : List (Fin d × Bool)) (y x : norm_Site d M) :
    mom_D l (fun v => G (y - v)) x =
      cov_diffs ((l.map fun e => -mom_st e).map (mom_pr M)) G (y - x) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    rw [mom_D_cons, mom_diff_apply, ih, ih, List.map_cons, List.map_cons, cov_diffs, cov_diff, map_neg]
    congr 2; abel

/-- The steps that belong to `D^l` at `x` and `D^l'` at `x'`. -/
def mom_steps (l l' : List (Fin d × Bool)) : List (Fin d → ℤ) :=
  (l.map fun e => -mom_st e) ++ l'.map mom_st

omit [NeZero M] in
lemma mom_steps_length (l l' : List (Fin d × Bool)) :
    (mom_steps l l').length = l.length + l'.length := by simp [mom_steps]

omit [NeZero M] in
/-- For a covariance `G(y - x)`. -/
lemma mom_DD_ker (G : norm_Site d M → ℝ) (l l' : List (Fin d × Bool)) (x x' : norm_Site d M) :
    mom_DD (fun x y => G (y - x)) l l' x x' =
      cov_diffs ((mom_steps l l').map (mom_pr M)) G (x' - x) := by
  change mom_D l (fun v => mom_D l' (fun y => G (y - v)) x') x = _
  simp only [mom_ker_right]
  rw [mom_ker_left (cov_diffs ((l'.map mom_st).map (mom_pr M)) G) l x' x, mom_steps, List.map_append,
    mom_diffs_append]

end DD

lemma mom_steps_ok (l l' : List (Fin 4 × Bool)) : ∀ b ∈ mom_steps l l', cov_IsStep b := by
  have h : ∀ e : Fin 4 × Bool, mom_st e = cov_unitZ e.1 ∨ mom_st e = -cov_unitZ e.1 := by
    rintro ⟨i, b⟩
    cases b
    · right; ext j; simp [mom_st, cov_unitZ, Pi.single_apply]; split_ifs <;> simp
    · left; rfl
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hb
    rcases h e with h | h
    · exact ⟨e.1, Or.inr (by rw [h])⟩
    · exact ⟨e.1, Or.inl (by rw [h, neg_neg])⟩
  · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hb
    exact ⟨e.1, h e⟩

/-! ### Exponential moments -/

section moment
variable {M : ℕ} [NeZero M]

/-- The index type of the differences of order at most `Q`. -/
abbrev mom_W (Q : ℕ) := Σ q : Fin (Q + 1), Fin q → Fin 4 × Bool

/-- The number of the differences of order at most `Q`. -/
def mom_nW (Q : ℕ) : ℕ := Fintype.card (mom_W Q)

omit [NeZero M] in
lemma mom_S_eq (R Q : ℕ) (T : Finset (norm_Site 4 M)) (f : norm_Site 4 M → ℝ) :
    mom_S R Q T f = ∑ w : mom_W Q, ∑ x ∈ T, ((R:ℝ) ^ (w.1 : ℕ) * norm_diffs w.2 f x) ^ 2 := by
  rw [mom_S, Finset.sum_range, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_pow, ← pow_mul, mul_comm (q:ℕ) 2]

/-- A quadratic form given by weights `a w x` on the differences in sets `T b`, `b ∈ X`: the general statement
with row sums. The weights of the row and of the column may differ, only the products are used. -/
theorem mom_form {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℕ}
    {S : Matrix (norm_Site 4 M) (norm_Site 4 M) ℝ} (hS : S.PosSemidef)
    (a : ι → mom_W Q → norm_Site 4 M → ℝ) {T : ℝ}
    (hr : ∀ b w x, ∑ b', ∑ w', ∑ x', |a b w x * a b' w' x' *
      mom_DD S (List.ofFn w.2) (List.ofFn w'.2) x x'| ≤ 1/4)
    (hT : ∑ b, ∑ w, ∑ x, a b w x ^ 2 * mom_DD S (List.ofFn w.2) (List.ofFn w.2) x x ≤ T) :
    Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 M) =>
        Real.exp (∑ b, ∑ w : mom_W Q, ∑ x, (a b w x * norm_diffs w.2 (WithLp.ofLp ζ) x) ^ 2))
        (multivariateGaussian 0 S) ∧
      ∫ ζ : EuclideanSpace ℝ (norm_Site 4 M),
        Real.exp (∑ b, ∑ w : mom_W Q, ∑ x, (a b w x * norm_diffs w.2 (WithLp.ofLp ζ) x) ^ 2)
          ∂(multivariateGaussian 0 S) ≤ Real.exp (2 * T) := by
  classical
  let A : Matrix (ι × mom_W Q × norm_Site 4 M) (norm_Site 4 M) ℝ :=
    fun j v => a j.1 j.2.1 j.2.2 * mom_D (List.ofFn j.2.1.2) (Pi.single v 1) j.2.2
  have h1 : ∀ i j, (A * S * A.transpose) i j = a i.1 i.2.1 i.2.2 * a j.1 j.2.1 j.2.2 *
      mom_DD S (List.ofFn i.2.1.2) (List.ofFn j.2.1.2) i.2.2 j.2.2 := by
    intro i j
    rw [mom_DD_eq, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by simp only [A]; ring
  have h2 : ∀ (ζ : EuclideanSpace ℝ (norm_Site 4 M)) j, ∑ v, A j v * ζ v =
      a j.1 j.2.1 j.2.2 * norm_diffs j.2.1.2 (WithLp.ofLp ζ) j.2.2 := by
    intro ζ j
    rw [mom_diffs_eq, mom_lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by simp only [A]; ring
  have h3 := mom_exp_quad_bd hS A (T := T) (fun i => by
    simp only [h1, Fintype.sum_prod_type]; exact hr _ _ _) (by
    simp only [h1, Fintype.sum_prod_type, ← pow_two]; exact hT)
  simp only [h2, Fintype.sum_prod_type] at h3
  exact h3

/-- The case of Lemma 3. -/
theorem mom_moment {P R n₀ : ℕ} (hR : 0 < R) (hRM : R ∣ M) (X : Finset (norm_Site 4 M))
    (hX : ↑X ⊆ (mom_grid R : Set (norm_Site 4 M)))
    {S : Matrix (norm_Site 4 M) (norm_Site 4 M) ℝ} (hS : S.PosSemidef) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (near : norm_Site 4 M → Finset (norm_Site 4 M)) (hn : ∀ x, (near x).card ≤ n₀)
    (h1 : ∀ l l' : List (Fin 4 × Bool), l.length ≤ P + 4 → l'.length ≤ P + 4 → ∀ x x',
      c * (R:ℝ) ^ (l.length + l'.length) * |mom_DD S l l' x x'| ≤ ε)
    (h0 : ∀ l l' : List (Fin 4 × Bool), l.length ≤ P + 4 → l'.length ≤ P + 4 → ∀ x, ∀ x' ∉ near x,
      mom_DD S l l' x x' = 0)
    (hrow : ε * (mom_nW (P + 4) * (65 + 2 * P) ^ 4 * n₀) ≤ 1/4) :
    Integrable (fun ζ : EuclideanSpace ℝ (norm_Site 4 M) =>
        Real.exp (c * ∑ b ∈ X, mom_S R (P + 4) (mom_star P R b) (WithLp.ofLp ζ))) (multivariateGaussian 0 S) ∧
      ∫ ζ : EuclideanSpace ℝ (norm_Site 4 M),
        Real.exp (c * ∑ b ∈ X, mom_S R (P + 4) (mom_star P R b) (WithLp.ofLp ζ))
          ∂(multivariateGaussian 0 S) ≤
        Real.exp (2 * (ε * (mom_nW (P + 4) * ((65 + 2 * P) * R) ^ 4) * X.card)) := by
  classical
  let a : X → mom_W (P + 4) → norm_Site 4 M → ℝ := fun b w x =>
    if x ∈ mom_star P R b then √c * (R:ℝ) ^ (w.1 : ℕ) else 0
  have hlen : ∀ w : mom_W (P + 4), (List.ofFn w.2).length ≤ P + 4 := fun w => by
    rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 w.1.2
  have hent : ∀ (b : X) w x (b' : X) w' x', |a b w x * a b' w' x' *
      mom_DD S (List.ofFn w.2) (List.ofFn w'.2) x x'| ≤
        if x' ∈ near x then (if x' ∈ mom_star P R b' then ε else 0) else 0 := by
    intro b w x b' w' x'
    by_cases hx : x' ∈ near x
    · rw [ite_eq_left hx]
      by_cases hx' : x' ∈ mom_star P R b'
      · by_cases hxb : x ∈ mom_star P R b
        · simp only [a, hx', hxb, ite_true]
          have := h1 _ _ (hlen w) (hlen w') x x'
          rw [List.length_ofFn, List.length_ofFn] at this
          refine le_trans (le_of_eq ?_) this
          rw [abs_mul, show √c * (R:ℝ) ^ (w.1:ℕ) * (√c * (R:ℝ) ^ (w'.1:ℕ)) = c * (R:ℝ) ^ ((w.1:ℕ) + w'.1) by
            rw [pow_add]; nth_rw 3 [← Real.mul_self_sqrt hc]; ring, abs_of_nonneg (by positivity)]
        · simp [a, hxb, hx', hε]
      · simp [a, hx']
    · rw [h0 _ _ (hlen w) (hlen w') x x' hx]; simp [hx]
  have hr : ∀ (b : X) w x, ∑ b' : X, ∑ w' : mom_W (P + 4), ∑ x', |a b w x * a b' w' x' *
      mom_DD S (List.ofFn w.2) (List.ofFn w'.2) x x'| ≤ 1/4 := by
    intro b w x
    refine le_trans ?_ hrow
    calc _ ≤ ∑ b' : X, ∑ w' : mom_W (P + 4), ∑ x',
          if x' ∈ near x then (if x' ∈ mom_star P R b' then ε else 0) else 0 :=
          Finset.sum_le_sum fun b' _ => Finset.sum_le_sum fun w' _ => Finset.sum_le_sum fun x' _ =>
            hent b w x b' w' x'
      _ = mom_nW (P + 4) * ∑ x' ∈ near x, ∑ b' ∈ X, if x' ∈ mom_star P R b' then ε else 0 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          rw [mom_nW]; congr 1
          rw [Finset.sum_coe_sort X fun b' => ∑ x', if x' ∈ near x then
            (if x' ∈ mom_star P R b' then ε else 0) else 0, Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ near x)]
          have e1 : ∑ x' ∈ univ.filter (· ∉ near x), ∑ b' ∈ X, (if x' ∈ near x then
            (if x' ∈ mom_star P R b' then ε else 0) else 0) = 0 :=
            Finset.sum_eq_zero fun x' hx' => Finset.sum_eq_zero fun b' _ => by
              simp [(Finset.mem_filter.1 hx').2]
          rw [e1, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun x' hx' => Finset.sum_congr rfl fun b' _ => by simp [hx']
      _ ≤ mom_nW (P + 4) * ∑ x' ∈ near x, (65 + 2 * P : ℝ) ^ 4 * ε := by
          gcongr with x' _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have : ((X.filter fun b => x' ∈ mom_star P R b).card : ℝ) ≤ (65 + 2 * P) ^ 4 := by
            exact_mod_cast mom_overlap hR hRM X hX x'
          gcongr
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : ((near x).card : ℝ) ≤ n₀ := by exact_mod_cast hn x
          calc _ ≤ (mom_nW (P + 4) : ℝ) * (n₀ * ((65 + 2 * P) ^ 4 * ε)) := by gcongr
            _ = _ := by ring
  have hT : ∑ b : X, ∑ w : mom_W (P + 4), ∑ x, a b w x ^ 2 *
      mom_DD S (List.ofFn w.2) (List.ofFn w.2) x x ≤
      ε * (mom_nW (P + 4) * ((65 + 2 * P) * R) ^ 4) * X.card := by
    calc _ ≤ ∑ b : X, ∑ w : mom_W (P + 4), ∑ x, if x ∈ mom_star P R (b : norm_Site 4 M) then ε else 0 := by
          refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun x _ => ?_
          have := (le_abs_self _).trans (hent b w x b w x)
          rw [← pow_two] at this
          refine this.trans ?_
          by_cases hx : x ∈ mom_star P R (b : norm_Site 4 M)
          · simp only [hx, ite_true]; split_ifs <;> simp [hε]
          · simp [hx]
      _ = ∑ b : X, mom_nW (P + 4) * ((mom_star P R (b : norm_Site 4 M)).card * ε) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mom_nW, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b : X, (mom_nW (P + 4) * (((65 + 2 * P) * R) ^ 4 * ε) : ℝ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have : ((mom_star P R (b : norm_Site 4 M)).card : ℝ) ≤ ((65 + 2 * P) * R) ^ 4 := by
            exact_mod_cast mom_star_card P R (b : norm_Site 4 M)
          gcongr
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]; ring
  have h3 := mom_form hS a hr hT
  have h4 : ∀ ζ : norm_Site 4 M → ℝ, ∑ b : X, ∑ w : mom_W (P + 4), ∑ x, (a b w x * norm_diffs w.2 ζ x) ^ 2 =
      c * ∑ b ∈ X, mom_S R (P + 4) (mom_star P R b) ζ := by
    intro ζ
    rw [Finset.mul_sum, ← Finset.sum_coe_sort X fun b => c * mom_S R (P + 4) (mom_star P R b) ζ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mom_S_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (mom_star P R (b : norm_Site 4 M)))]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [a, hx, ite_true]
      rw [mul_assoc, mul_pow (√c), Real.sq_sqrt hc]
    · intro x _ hx
      simp [a, hx]
  simp only [h4] at h3
  exact h3

end moment
end Rg
