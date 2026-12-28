import FixedCoupling.RgSY8

/-!
**Proposition 1, first bound in (1)** of `t1_t7_localisation.md`:
`|c_S| |X| h^p R^{-q} ≤ C ‖F‖_{h,T(0)}`.

`sY_Nm p h R f A` is `‖f‖_{h,Φ} ≤ A`, `sY_Bd p h R n F a` is `(1/n!)‖DⁿF(0)‖_h ≤ a` (product
directions). The constant depends on `d`, the number `p` of differences in the norm and `C₀` only.

DIFFERENCE FROM THE TEXT. The norms are used through these inequalities. The hypothesis on the region
is: all sites of `Y` are within `C₀ R` of the barycentre of `X`, which for small polymers is a remark
in the text (`C₀` a number) and for a site its assumption. The bound is order by order (only the norm of
the derivative of the order of the monomial enters), and holds for every `p`, `R > 0`.
-/

open Finset

namespace Rg
open sY_Idx

/-! ### Finite differences of a smooth function with compact support -/
section Diff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated finite differences with steps in a list. -/
def sY_fd : List E → (E → ℝ) → E → ℝ
  | [], G => G
  | w :: l, G => sY_fd l fun x => G (x + w) - G x

lemma sY_fd_bound (l : List E) {δ : ℝ} (hl : ∀ w ∈ l, ‖w‖ ≤ δ) {G : E → ℝ} {B : ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hB : ∀ k ≤ l.length, ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ B) (x : E) :
    |sY_fd l G x| ≤ B * δ ^ l.length := by
  induction l generalizing G B with
  | nil => simpa [sY_fd] using hB 0 le_rfl x
  | cons w l ih =>
    have hsh : ContDiff ℝ (⊤ : ℕ∞) fun x => G (x + w) := hG.comp (contDiff_id.add contDiff_const)
    have key : ∀ k ≤ l.length, ∀ x,
        ‖iteratedFDeriv ℝ k (fun x => G (x + w) - G x) x‖ ≤ B * δ := by
      intro k hk x
      have h1 : iteratedFDeriv ℝ k (fun x => G (x + w) - G x) x =
          iteratedFDeriv ℝ k G (x + w) - iteratedFDeriv ℝ k G x := by
        rw [← iteratedFDeriv_comp_add_right]
        exact iteratedFDeriv_sub_apply (f := fun x => G (x + w)) (g := G)
          (hsh.of_le (by exact_mod_cast le_top)).contDiffAt (hG.of_le (by exact_mod_cast le_top)).contDiffAt
      have hd : Differentiable ℝ (iteratedFDeriv ℝ k G) :=
        hG.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top k)
      have h2 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ k G)
        (C := B) (s := Set.univ) (x := x) (y := x + w) (fun y _ => hd y)
        (fun y _ => by rw [norm_fderiv_iteratedFDeriv]; exact hB (k + 1) (by simpa using hk) y)
        convex_univ trivial trivial
      rw [h1]
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) x)
      calc _ ≤ B * ‖x + w - x‖ := h2
        _ ≤ B * δ := by rw [add_sub_cancel_left]; gcongr; exact hl w (by simp)
    have := ih (fun v hv => hl v (by simp [hv])) (hsh.sub hG) key
    simp only [sY_fd, List.length_cons]
    calc _ ≤ _ := this
      _ = _ := by ring

lemma sY_deriv_bdd {G : E → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hc : HasCompactSupport G) (p : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ k ≤ p, ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ B := by
  have h : ∀ k : ℕ, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ B := fun k =>
    (hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv k)
  choose B hB using h
  have hB0 : ∀ k, 0 ≤ B k := fun k => (norm_nonneg _).trans (hB k 0)
  refine ⟨∑ k ∈ range (p + 1), B k, Finset.sum_nonneg fun k _ => hB0 k, fun k hk x => (hB k x).trans ?_⟩
  exact Finset.single_le_sum (f := B) (fun k _ => hB0 k) (by simp; omega)
end Diff

variable {d : ℕ} {Y : Finset (sY_Site d)}

/-- A step to a neighbour, forward or backward. -/
def sY_stp (b : Bool × Fin d) : sY_Site d := if b.1 then sY_e b.2 else -sY_e b.2

/-- Products of forward and backward differences on the lattice. -/
def sY_nab : List (Bool × Fin d) → (sY_Site d → ℝ) → sY_Site d → ℝ
  | [], f => f
  | b :: l, f => sY_nab l fun x => f (x + sY_stp b) - f x

/-- `‖f‖_{h,Φ} ≤ A`: `R^q |D^q f| ≤ h A` for all products of `q ≤ p` differences. -/
def sY_Nm (p : ℕ) (h R : ℝ) (f : sY_Site d → ℝ) (A : ℝ) : Prop :=
  ∀ l : List (Bool × Fin d), l.length ≤ p → ∀ x, R ^ l.length * |sY_nab l f x| ≤ h * A

/-- `(1/n!) ‖D^n F(0)‖_h ≤ a`. -/
def sY_Bd (p : ℕ) (h R : ℝ) (n : ℕ) (F : (Y → ℝ) → ℝ) (a : ℝ) : Prop :=
  ∀ (f : Fin n → sY_Site d → ℝ) (A : Fin n → ℝ), (∀ i, sY_Nm p h R (f i) (A i)) →
    (n.factorial : ℝ)⁻¹ * |iteratedFDeriv ℝ n F 0 fun i => sY_res Y (f i)| ≤ a * ∏ i, A i

lemma sY_nab_scale (l : List (Bool × Fin d)) (Ψ : (Fin d → ℝ) → ℝ) (s R : ℝ) (z : Fin d → ℝ)
    (x : sY_Site d) :
    sY_nab l (fun x => s * Ψ fun i => ((x i : ℝ) - z i) / R) x =
      s * sY_fd (l.map fun b => fun i => (sY_stp b i : ℝ) / R) Ψ (fun i => ((x i : ℝ) - z i) / R) := by
  induction l generalizing Ψ with
  | nil => rfl
  | cons b l ih =>
    simp only [sY_nab, List.map_cons, sY_fd]
    rw [← ih]
    congr 1; ext y
    rw [← mul_sub]; congr 3; ext i; simp; ring

/-- A smooth bump on the scale `R` has the expected norm. -/
lemma sY_nm_scale {Ψ : (Fin d → ℝ) → ℝ} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) {p : ℕ} {B : ℝ}
    (hB : ∀ k ≤ p, ∀ x, ‖iteratedFDeriv ℝ k Ψ x‖ ≤ B) {h R s : ℝ} (hh : 0 < h) (hR : 0 < R)
    (hs : 0 ≤ s) (z : Fin d → ℝ) :
    sY_Nm p h R (fun x => s * Ψ fun i => ((x i : ℝ) - z i) / R) (B * s / h) := by
  intro l hl x
  have h1 := sY_fd_bound (l.map fun b => fun i => (sY_stp b i : ℝ) / R) (δ := 1 / R) (fun w hw => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hw
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hR]
      gcongr
      unfold sY_stp sY_e
      split_ifs <;> simp only [Pi.neg_apply, Pi.single_apply] <;> split_ifs <;> simp)
    hΨ (fun k hk => hB k (hk.trans (by simpa using hl))) (fun i => ((x i : ℝ) - z i) / R)
  rw [List.length_map] at h1
  rw [sY_nab_scale, abs_mul, abs_of_nonneg hs]
  calc _ ≤ R ^ l.length * (s * (B * (1 / R) ^ l.length)) := by gcongr
    _ = _ := by rw [one_div, inv_pow]; field_simp

lemma sY_nm_one (p : ℕ) {h R : ℝ} (hh : 0 < h) : sY_Nm (d := d) p h R 1 (1 / h) := by
  have : ∀ l : List (Bool × Fin d), l ≠ [] → ∀ c : ℝ, ∀ x, sY_nab l (fun _ => c) x = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro _ c x
      simp only [sY_nab, sub_self]
      by_cases hl : l = []
      · subst hl; rfl
      · exact ih hl 0 x
  intro l _ x
  by_cases hl : l = []
  · subst hl; simp [sY_nab]; field_simp; norm_num
  · rw [show (1 : sY_Site d → ℝ) = fun _ => 1 from rfl, this l hl]; simp; field_simp; norm_num

/-- Test functions that agree with the coordinate functions on a region of size `C₀ R`. -/
lemma sY_cut (d p : ℕ) (C0 : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (h R : ℝ), 0 < h → 0 < R → ∀ z : Fin d → ℝ,
    (∀ μ, ∃ f, sY_Nm p h R f (B * R / h) ∧
      ∀ x : sY_Site d, (∀ i, |(x i : ℝ) - z i| ≤ C0 * R) → f x = sY_u z μ x) ∧
    ∀ μ ν, ∃ f, sY_Nm p h R f (B * R ^ 2 / h) ∧
      ∀ x : sY_Site d, (∀ i, |(x i : ℝ) - z i| ≤ C0 * R) → f x = sY_u z μ x * sY_u z ν x := by
  let χ : ContDiffBump (0 : Fin d → ℝ) := ⟨|C0| + 1, |C0| + 2, by positivity, by linarith⟩
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (χ : (Fin d → ℝ) → ℝ) := χ.contDiff
  have c1 : ∀ μ, ContDiff ℝ (⊤ : ℕ∞) fun y : Fin d → ℝ => χ y * y μ := fun μ =>
    hχ.mul (by fun_prop)
  have c2 : ∀ μ ν, ContDiff ℝ (⊤ : ℕ∞) fun y : Fin d → ℝ => χ y * (y μ * y ν) := fun μ ν =>
    hχ.mul (by fun_prop)
  have h1 := fun μ => sY_deriv_bdd (c1 μ) χ.hasCompactSupport.mul_right p
  have h2 := fun μ ν => sY_deriv_bdd (c2 μ ν) χ.hasCompactSupport.mul_right p
  choose B1 b1 hB1 using h1
  choose B2 b2 hB2 using h2
  have n1 : 0 ≤ ∑ μ, B1 μ := Finset.sum_nonneg fun μ _ => b1 μ
  have n2 : 0 ≤ ∑ μ, ∑ ν, B2 μ ν := Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => b2 μ ν
  have hone : ∀ (R : ℝ), 0 < R → ∀ (z : Fin d → ℝ) (x : sY_Site d), (∀ i, |(x i : ℝ) - z i| ≤ C0 * R) →
      χ (fun i => ((x i : ℝ) - z i) / R) = 1 := by
    intro R hR z x hx
    refine χ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    refine (hx i).trans ?_
    gcongr
    change C0 ≤ |C0| + 1
    linarith [le_abs_self C0]
  refine ⟨∑ μ, B1 μ + ∑ μ, ∑ ν, B2 μ ν, by positivity, fun h R hh hR z => ⟨fun μ => ?_, fun μ ν => ?_⟩⟩
  · refine ⟨_, sY_nm_scale (c1 μ) (fun k hk x => (hB1 μ k hk x).trans ?_) hh hR hR.le z, fun x hx => ?_⟩
    · have := Finset.single_le_sum (f := B1) (fun μ _ => b1 μ) (Finset.mem_univ μ); linarith
    · simp only [hone R hR z x hx, sY_u]; field_simp
  · refine ⟨_, sY_nm_scale (c2 μ ν) (fun k hk x => (hB2 μ ν k hk x).trans ?_) hh hR
      (by positivity : 0 ≤ R ^ 2) z, fun x hx => ?_⟩
    · have a := Finset.single_le_sum (f := B2 μ) (fun ν _ => b2 μ ν) (Finset.mem_univ ν)
      have b := Finset.single_le_sum (f := fun μ => ∑ ν, B2 μ ν)
        (fun μ _ => Finset.sum_nonneg fun ν _ => b2 μ ν) (Finset.mem_univ μ)
      linarith
    · simp only [hone R hR z x hx, sY_u]; field_simp

/-- Number of differences in a monomial. -/
def sY_dif : sY_Idx d → ℕ
  | d1 _ => 1 | dd _ => 2 | gg _ => 2 | _ => 0

lemma sY_loc_d1 (X : Finset (sY_Site d)) {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (μ : Fin d) :
    sY_loc X F (d1 μ) = sY_B F (sY_u (sY_bar X) μ) 1 / X.card := by
  simp only [sY_loc]
  rw [sY_pr_add, sY_pr_fst F (sY_u _ μ), sY_pr_snd hF (sY_u _ μ), add_halves]

lemma sY_loc_dd (X : Finset (sY_Site d)) {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (p : sY_Pr d) :
    sY_loc X F (dd p) = (sY_kap p)⁻¹ *
      (sY_B F (sY_u (sY_bar X) p.1.1 * sY_u (sY_bar X) p.1.2) 1 / X.card -
        sY_B F 1 1 / X.card * sY_M X p.1.1 p.1.2) := by
  simp only [sY_loc]
  have a := sY_pr_fst F (sY_u (sY_bar X) p.1.1 * sY_u (sY_bar X) p.1.2)
  have b := sY_pr_snd hF (sY_u (sY_bar X) p.1.1 * sY_u (sY_bar X) p.1.2)
  simp only [Pi.mul_apply] at a b
  rw [sY_pr_add, a, b, add_halves, sY_pr_one_two]; ring

lemma sY_loc_gg (X : Finset (sY_Site d)) {F : (Y → ℝ) → ℝ} (hF : ContDiff ℝ 4 F) (p : sY_Pr d) :
    sY_loc X F (gg p) = (sY_kap p)⁻¹ *
      (sY_B F (sY_u (sY_bar X) p.1.1) (sY_u (sY_bar X) p.1.2) / X.card -
        sY_B F 1 1 / X.card * sY_M X p.1.1 p.1.2) := by
  simp only [sY_loc]
  rw [sY_pr_add, sY_pr_two, sY_pr_two, sY_B_symm hF (sY_u _ p.1.2), add_halves, sY_pr_one_two]; ring

lemma sY_B_le {p : ℕ} {h R : ℝ} {F : (Y → ℝ) → ℝ} {N : ℝ} (hN : sY_Bd p h R 2 F N)
    {v w f g : sY_Site d → ℝ} {A A' : ℝ} (hf : sY_Nm p h R f A) (hg : sY_Nm p h R g A')
    (ev : ∀ y ∈ Y, f y = v y) (ew : ∀ y ∈ Y, g y = w y) : |sY_B F v w| ≤ 2 * (N * (A * A')) := by
  have := hN ![f, g] ![A, A'] (fun i => by fin_cases i <;> assumption)
  have e : (fun i => sY_res Y (![f, g] i)) = ![sY_res Y v, sY_res Y w] := by
    ext i y; fin_cases i
    · exact ev y y.2
    · exact ew y y.2
  rw [e, Fin.prod_univ_two] at this
  norm_num at this
  unfold sY_B; linarith

/-- **Proposition 1, first bound in (1)**: `|c_S| |X| h^p R^{-q} ≤ C (1/p!)‖D^p F(0)‖_h`, `C`
depending on the dimension, the number of differences and the size `C₀ R` of the region only. -/
theorem sY_loc_bound (d p : ℕ) (C0 : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h R : ℝ), 0 < h → 0 < R →
    ∀ (Y X : Finset (sY_Site d)), (∀ x ∈ X, sY_Near Y x) → X.Nonempty →
    (∀ y ∈ Y, ∀ i, |(y i : ℝ) - sY_bar X i| ≤ C0 * R) →
    ∀ F : (Y → ℝ) → ℝ, ContDiff ℝ 4 F → ∀ (S : sY_Idx d) (N : ℝ), 0 ≤ N →
      sY_Bd p h R (sY_deg S) F N →
      |sY_loc X F S| * X.card * h ^ sY_deg S / R ^ sY_dif S ≤ C * N := by
  obtain ⟨B, hB, hcut⟩ := sY_cut d p C0
  refine ⟨1 + 2 * B + 2 * B ^ 2 + 2 * C0 ^ 2, by nlinarith [sq_nonneg B, sq_nonneg C0], ?_⟩
  intro h R hh hR Y X hX h0 hY F hF S N hN hbd
  obtain ⟨cu, cs⟩ := hcut h R hh hR (sY_bar X)
  have hn : (0 : ℝ) < X.card := by exact_mod_cast h0.card_pos
  have h1 := sY_nm_one (d := d) p (R := R) hh
  have hle : ∀ t : ℝ, t ≤ 1 + 2 * B + 2 * B ^ 2 + 2 * C0 ^ 2 → t * N ≤
      (1 + 2 * B + 2 * B ^ 2 + 2 * C0 ^ 2) * N := fun t ht => mul_le_mul_of_nonneg_right ht hN
  have hC := sq_nonneg C0
  have hB2 := sq_nonneg B
  have hM : ∀ μ ν, |sY_M X μ ν| ≤ C0 ^ 2 * R ^ 2 := fun μ ν => by
    unfold sY_M
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ x ∈ X, |sY_u (sY_bar X) μ x * sY_u (sY_bar X) ν x| ≤ C0 ^ 2 * R ^ 2 := fun x hx => by
      have a := hY x (sY_near_mem (hX x hx)).1
      rw [abs_mul]
      calc _ ≤ (C0 * R) * (C0 * R) := mul_le_mul (a μ) (a ν) (abs_nonneg _) ((abs_nonneg _).trans (a μ))
        _ = _ := by ring
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans_eq ?_
    simp; ring
  have hk : ∀ q : sY_Pr d, |(sY_kap q)⁻¹| ≤ 1 := fun q => by
    unfold sY_kap; split_ifs <;> norm_num [abs_of_pos]
  have hdd : ∀ (q : sY_Pr d) (b t : ℝ), |b| ≤ 2 * (N * (t * R ^ 2 / h ^ 2)) → |sY_B F 1 1| ≤ 2 * (N * (1 / h * (1 / h))) →
      |(sY_kap q)⁻¹ * (b / X.card - sY_B F 1 1 / X.card * sY_M X q.1.1 q.1.2)| * X.card * h ^ 2 / R ^ 2 ≤
        (2 * t + 2 * C0 ^ 2) * N := by
    intro q b t hb h11
    have e : b / X.card - sY_B F 1 1 / X.card * sY_M X q.1.1 q.1.2 =
        (b - sY_B F 1 1 * sY_M X q.1.1 q.1.2) / X.card := by ring
    rw [e, abs_mul, abs_div, abs_of_pos hn]
    have a : |b - sY_B F 1 1 * sY_M X q.1.1 q.1.2| ≤ 2 * (N * (t * R ^ 2 / h ^ 2)) +
        2 * (N * (1 / h * (1 / h))) * (C0 ^ 2 * R ^ 2) := by
      refine (abs_sub _ _).trans (add_le_add hb ?_)
      rw [abs_mul]; exact mul_le_mul h11 (hM _ _) (abs_nonneg _) (by positivity)
    calc _ = |(sY_kap q)⁻¹| * |b - sY_B F 1 1 * sY_M X q.1.1 q.1.2| * (h ^ 2 / R ^ 2) := by field_simp
      _ ≤ 1 * (2 * (N * (t * R ^ 2 / h ^ 2)) + 2 * (N * (1 / h * (1 / h))) * (C0 ^ 2 * R ^ 2)) *
          (h ^ 2 / R ^ 2) := by gcongr; exact hk q
      _ = _ := by field_simp
  cases S with
  | one =>
    have hbd : sY_Bd p h R 0 F N := hbd
    have := hbd (fun _ => 1) (fun _ => 1 / h) (fun _ => h1)
    simp at this
    simp only [sY_loc, sY_deg, sY_dif, pow_zero, mul_one, div_one]
    rw [abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne']
    have := hle 1 (by linarith)
    linarith
  | four =>
    have hbd : sY_Bd p h R 4 F N := hbd
    have := hbd (fun _ => 1) (fun _ => 1 / h) (fun _ => h1)
    simp only [sY_deg]
    simp only [sY_loc, sY_dif, pow_zero, div_one, sY_pr_four, sY_Q]
    rw [abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne', abs_div]
    norm_num [Nat.factorial] at this ⊢
    have e : |iteratedFDeriv ℝ 4 F 0 fun _ => sY_res Y 1| / 24 * h ^ 4 ≤ N * (h ^ 4)⁻¹ * h ^ 4 := by
      gcongr; linarith
    rw [mul_assoc, inv_mul_cancel₀ (by positivity)] at e
    have := hle 1 (by linarith)
    linarith
  | two =>
    have := sY_B_le hbd h1 h1 (v := 1) (w := 1) (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [sY_loc, sY_deg, sY_dif, pow_zero, div_one, sY_pr_one_two]
    rw [abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne', abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc _ ≤ 2 * (N * (1 / h * (1 / h))) / 2 * h ^ 2 := by gcongr
      _ = 1 * N := by field_simp
      _ ≤ _ := hle 1 (by linarith)
  | d1 μ =>
    obtain ⟨f, hf, ef⟩ := cu μ
    have := sY_B_le hbd hf h1 (v := sY_u (sY_bar X) μ) (w := 1) (fun y hy => ef y (hY y hy)) (fun _ _ => rfl)
    rw [sY_loc_d1 X hF]
    simp only [sY_deg, sY_dif, pow_one]
    rw [abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne']
    calc _ ≤ 2 * (N * (B * R / h * (1 / h))) * h ^ 2 / R := by gcongr
      _ = 2 * B * N := by field_simp
      _ ≤ _ := hle _ (by linarith)
  | dd q =>
    have h11 := sY_B_le hbd h1 h1 (v := 1) (w := 1) (fun _ _ => rfl) (fun _ _ => rfl)
    obtain ⟨f, hf, ef⟩ := cs q.1.1 q.1.2
    have := sY_B_le hbd hf h1 (v := sY_u (sY_bar X) q.1.1 * sY_u (sY_bar X) q.1.2) (w := 1)
      (fun y hy => ef y (hY y hy)) (fun _ _ => rfl)
    rw [sY_loc_dd X hF]
    exact (hdd q _ B (this.trans_eq (by field_simp)) h11).trans (hle _ (by linarith))
  | gg q =>
    have h11 := sY_B_le hbd h1 h1 (v := 1) (w := 1) (fun _ _ => rfl) (fun _ _ => rfl)
    obtain ⟨f, hf, ef⟩ := cu q.1.1
    obtain ⟨g, hg, eg⟩ := cu q.1.2
    have := sY_B_le hbd hf hg (v := sY_u (sY_bar X) q.1.1) (w := sY_u (sY_bar X) q.1.2)
      (fun y hy => ef y (hY y hy)) (fun y hy => eg y (hY y hy))
    rw [sY_loc_gg X hF]
    exact (hdd q _ (B ^ 2) (this.trans_eq (by field_simp)) h11).trans (hle _ (by linarith))

end Rg
