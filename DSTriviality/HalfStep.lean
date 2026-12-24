module

public import DSTriviality.HalfBox

/-!
# From one half of a box to the box

* `deriv_low`: for `Y = ∑ t(x) b(y) ⟨φ_x φ_y⟩` with weights `t, b ≥ 0`, `dY/dJ ≥ ½ ∑_{u,v} A_{uv} |a_u c_v - a_v c_u|` with `a_u = ⟨φ_u ∑ t φ⟩`, `c_u = ⟨φ_u ∑ b φ⟩`.
* `half_step`: if `X = ⟨S_T²⟩_T/|T|` at the coupling `J₁` is at least `64 l/(J₂ - J₁)`, then `⟨S_V²⟩_V/|V| ≥ (3/2) X` at `J₂`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current
open Spin (Law gV G G4)
open GS (WickLaw c4)

section general
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Measure ℝ}

lemma deriv_low (hρ : Law ρ) (hw : WickLaw ρ) {A : ι → ι → ℝ≥0} (sA : ∀ x y, A x y = A y x) (dA : ∀ x, A x x = 0) {t b : ι → ℝ} (t0 : ∀ x, 0 ≤ t x) (b0 : ∀ x, 0 ≤ b x)
    (J : ℝ≥0) : ∃ D : ℝ, HasDerivAt (fun s : ℝ => ∑ x, ∑ y, t x * b y * G ρ (fun u v => s * A u v) x y) D J ∧
      1 / 2 * ∑ u, ∑ v, A u v * |(∑ x, t x * G ρ (fun u v => (J : ℝ) * A u v) u x) * (∑ y, b y * G ρ (fun u v => (J : ℝ) * A u v) v y)
        - (∑ x, t x * G ρ (fun u v => (J : ℝ) * A u v) v x) * (∑ y, b y * G ρ (fun u v => (J : ℝ) * A u v) u y)| ≤ D := by
  set M : ℝ → Matrix ι ι ℝ := fun s u v => s * A u v with hM
  let A' : Matrix ι ι ℝ := fun u v => A u v
  have eM : ∀ s : ℝ, (0 : Matrix ι ι ℝ) + s • A' = M s := fun s => by
    ext u v
    change 0 + s * (A u v : ℝ) = s * A u v
    rw [zero_add]
  have d : ∀ x y, HasDerivAt (fun s : ℝ => G ρ (M s) x y) (1 / 2 * ∑ u, ∑ v, (A u v : ℝ) * c4 ρ (M J) x y u v) J := fun x y => by
    have := Src.st_derivK hρ (0 : Matrix ι ι ℝ) A' 0 ((Spin.tm_coord x).mul (Spin.tm_coord y)) (J : ℝ)
    simp only [eM, Src.st_ev] at this
    exact this
  refine ⟨∑ x, ∑ y, t x * b y * (1 / 2 * ∑ u, ∑ v, (A u v : ℝ) * c4 ρ (M J) x y u v), HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (d x y).const_mul _, ?_⟩
  set g := G ρ (M J) with hg
  have gs : ∀ x y, g x y = g y x := Spin.G_symm ρ (M J)
  have w : ∀ x y u v, |g x u * g y v - g x v * g y u| ≤ c4 ρ (M J) x y u v := fun x y u v => by
    have e : M J = fun u v => ((J * A u v : ℝ≥0) : ℝ) := by ext u v; simp [hM]
    have p : ∀ u v, g u v * g x y + g u y * g x v ≤ g x u * g y v + G4 ρ (M J) x u y v := fun u v => by
      have := hw (fun u v => J * A u v) (fun x y => by rw [sA]) (fun x => by rw [dA, mul_zero]) x u y v
      rw [← e] at this; exact this
    have q : ∀ u v, G4 ρ (M J) x u y v = G4 ρ (M J) x y u v := fun u v => by unfold G4; congr 1; ext φ; ring
    have q' : G4 ρ (M J) x y v u = G4 ρ (M J) x y u v := by unfold G4; congr 1; ext φ; ring
    have a := p u v
    have b := p v u
    rw [q] at a b
    rw [q'] at b
    unfold c4
    change _ ≤ G4 ρ (M J) x y u v - g x y * g u v
    rw [abs_le]
    rw [gs u y] at a
    rw [gs v u, gs v y] at b
    constructor <;> linarith
  have r : ∀ u v, |(∑ x, t x * g u x) * (∑ y, b y * g v y) - (∑ x, t x * g v x) * ∑ y, b y * g u y| ≤ ∑ x, ∑ y, t x * b y * c4 ρ (M J) x y u v := fun u v => by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    have : t x * g u x * (b y * g v y) - t x * g v x * (b y * g u y) = t x * b y * (g x u * g y v - g x v * g y u) := by rw [gs u x, gs v y, gs v x, gs u y]; ring
    rw [this, abs_mul, abs_of_nonneg (mul_nonneg (t0 x) (b0 y))]
    exact mul_le_mul_of_nonneg_left (w x y u v) (mul_nonneg (t0 x) (b0 y))
  calc _ ≤ 1 / 2 * ∑ u, ∑ v, (A u v : ℝ) * ∑ x, ∑ y, t x * b y * c4 ρ (M J) x y u v :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (r u v) (NNReal.coe_nonneg _)) (by norm_num)
    _ = _ := by
        have sw : ∀ F : ι → ι → ι → ι → ℝ, ∑ u, ∑ v, ∑ x, ∑ y, F u v x y = ∑ x, ∑ y, ∑ u, ∑ v, F u v x y := fun F => by
          calc _ = ∑ u, ∑ x, ∑ v, ∑ y, F u v x y := sum_congr rfl fun u _ => sum_comm
            _ = ∑ x, ∑ u, ∑ v, ∑ y, F u v x y := sum_comm
            _ = ∑ x, ∑ u, ∑ y, ∑ v, F u v x y := sum_congr rfl fun x _ => sum_congr rfl fun u _ => sum_comm
            _ = _ := sum_congr rfl fun x _ => sum_comm
        simp only [mul_sum]
        rw [sw]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

end general

variable {ρ : Measure ℝ} {J : ℝ≥0} {V : Finset Z4} {i : Fin 4} {l : ℕ}

open Classical in
/-- Nearest neighbours. -/
noncomputable def adj (x y : Z4) : ℝ≥0 := if Spin.nn x y then 1 else 0

lemma adj_symm (x y : Z4) : adj x y = adj y x := by unfold adj; rw [Spin.nn_symm (x := x)]

/-- `⟨S_V²⟩_V`. -/
noncomputable def SM (ρ : Measure ℝ) (J : ℝ≥0) (V : Finset Z4) : ℝ := ∑ x ∈ V, ∑ y ∈ V, gV ρ (fl J) V x y

lemma gV_monoJ (hρ : Law ρ) {J J' : ℝ≥0} (h : J ≤ J') (V : Finset Z4) (x y : Z4) : gV ρ (fl J) V x y ≤ gV ρ (fl J') V x y := by
  unfold gV
  split_ifs
  · exact Spin.griffiths2 hρ (fun _ _ => fl_nonneg _ _) (fun a b => by unfold fl; split_ifs; exacts [by exact_mod_cast h, le_rfl]) _ _
  · exact le_rfl

lemma SM_mono (hρ : Law ρ) {J J' : ℝ≥0} (h : J ≤ J') {V W : Finset Z4} (hV : V ⊆ W) : SM ρ J V ≤ SM ρ J' W := by
  have g0 := fun x y => Spin.gV_nonneg hρ (K := fl J') fl_nonneg W x y
  calc _ ≤ ∑ x ∈ V, ∑ y ∈ V, gV ρ (fl J') W x y := sum_le_sum fun x _ => sum_le_sum fun y _ => (gV_monoJ hρ h V x y).trans (Spin.gV_mono hρ fl_nonneg hV x y)
    _ ≤ ∑ x ∈ V, ∑ y ∈ W, gV ρ (fl J') W x y := sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hV fun y _ _ => g0 x y
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hV fun x _ _ => sum_nonneg fun y _ => g0 x y

/-- `⟨S_T S_B⟩` as a function of a real coupling. -/
noncomputable def YY (ρ : Measure ℝ) (i : Fin 4) (V : Finset Z4) (s : ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, (if 1 ≤ x.1 i then 1 else 0) * (if ¬ 1 ≤ y.1 i then 1 else 0) * G ρ (fun u v : V => s * (adj u.1 v.1 : ℝ)) x y

lemma mat_eq (J : ℝ≥0) (V : Finset Z4) : (fun u v : V => (J : ℝ) * (adj u.1 v.1 : ℝ)) = fun u v : V => fl J u v := by
  ext u v; unfold fl adj; split_ifs <;> simp

lemma gV_sub (x y : V) : gV ρ (fl J) V x y = G ρ (fun u v : V => fl J u v) x y := by unfold gV; rw [dite_eq_left ⟨x.2, y.2⟩]

lemma RT_sub (u : V) : ∑ x : V, (if 1 ≤ x.1 i then 1 else 0) * G ρ (fun u v : V => fl J u v) u x = RT ρ J i V u := by
  unfold RT up
  rw [sum_filter, ← sum_coe_sort V]
  exact sum_congr rfl fun x _ => by rw [gV_sub]; split_ifs <;> simp

lemma RB_sub (u : V) : ∑ x : V, (if ¬ 1 ≤ x.1 i then 1 else 0) * G ρ (fun u v : V => fl J u v) u x = RB ρ J i V u := by
  unfold RB lo
  rw [sum_filter, ← sum_coe_sort V]
  exact sum_congr rfl fun x _ => by rw [gV_sub]; split_ifs <;> simp

lemma YY_eq (J : ℝ≥0) : YY ρ i V J = ∑ u ∈ up i V, RB ρ J i V u := by
  unfold YY up
  rw [sum_filter, ← sum_coe_sort V]
  refine sum_congr rfl fun x _ => ?_
  rw [mat_eq, ← RB_sub]
  split_ifs with h
  · simp only [one_mul]
  · simp only [zero_mul, sum_const_zero]

/-- **The inequality for the two halves.** -/
theorem half_deriv (S : Slab i l V) (l1 : 1 ≤ l) (hρ : Law ρ) (hw : WickLaw ρ) (J : ℝ≥0) :
    ∃ D, HasDerivAt (YY ρ i V) D J ∧ (∑ u ∈ up i V, RT ρ J i V u - ∑ u ∈ up i V, RB ρ J i V u) ^ 2 ≤ 32 * l * #(up i V) * D := by
  classical
  obtain ⟨D, h1, h2⟩ := deriv_low (ι := V) hρ hw (A := fun u v => adj u.1 v.1) (fun x y => adj_symm _ _) (fun x => ite_eq_right Spin.nn_ne)
    (t := fun x => if 1 ≤ x.1 i then 1 else 0) (b := fun y => if ¬ 1 ≤ y.1 i then 1 else 0) (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num) J
  refine ⟨D, h1, ?_⟩
  simp only [mat_eq, RT_sub, RB_sub] at h2
  set F : Z4 → Z4 → ℝ := fun u v => (adj u v : ℝ) * |RT ρ J i V u * RB ρ J i V v - RT ρ J i V v * RB ρ J i V u| with hF
  have F0 : ∀ u v, 0 ≤ F u v := fun u v => mul_nonneg (NNReal.coe_nonneg _) (abs_nonneg _)
  have a : ∑ u ∈ V.filter fun u => 0 ≤ u i ∧ u i < (l : ℤ), WW ρ J i V u ≤ ∑ u : V, ∑ v : V, F u v := by
    rw [sum_coe_sort V fun u => ∑ v : V, F u v]
    refine le_trans (sum_le_sum fun u hu => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => sum_nonneg fun v _ => F0 _ _)
    obtain ⟨uV, u0, ul⟩ := mem_filter.1 hu
    rw [sum_coe_sort V fun v => F u v]
    have n : Spin.nn u (Function.update u i (u i + 1)) := ⟨i, Or.inr (by rw [Function.update_self]; ring), fun j hj => by rw [Function.update_of_ne hj]⟩
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun v => F u v) (fun v _ => F0 u v) (S.upd u uV (u i + 1) (by omega) (by omega)))
    have q : adj u (Function.update u i (u i + 1)) = 1 := ite_eq_left n
    simp only [hF, q, NNReal.coe_one, one_mul]; rfl
  have b := S.lines (J := J) hρ
  have c := sum_mul_sq_le_sq_mul_sq (up i V) (fun _ => (1 : ℝ)) fun u => RT ρ J i V u - RB ρ J i V u
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sum_sub_distrib] at c
  have l0 : (0 : ℝ) < l := by exact_mod_cast l1
  have e : ∑ u ∈ V.filter fun u => 0 ≤ u i ∧ u i < (l : ℤ), WW ρ J i V u ≤ 2 * D := by linarith
  calc _ ≤ _ := c
    _ ≤ #(up i V) * (16 * l * (2 * D)) := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left e (by positivity))) (Nat.cast_nonneg _)
    _ = _ := by ring

lemma SM_split (S : Slab i l V) (hρ : Law ρ) (J : ℝ≥0) : SM ρ J V = 2 * ∑ u ∈ up i V, RT ρ J i V u + 2 * ∑ u ∈ up i V, RB ρ J i V u := by
  have e : ∀ u, ∑ y ∈ V, gV ρ (fl J) V u y = RT ρ J i V u + RB ρ J i V u := RT_add
  unfold SM
  simp only [e]
  rw [← sum_filter_add_sum_filter_not V (fun x => 1 ≤ x i)]
  change ∑ x ∈ up i V, _ + ∑ x ∈ lo i V, _ = _
  rw [S.lo_up]
  simp only [S.RB_eq hρ, Spin.refl_refl, sum_add_distrib]
  ring

/-- **From one half to the box.** -/
theorem half_step (S : Slab i l V) (l1 : 1 ≤ l) (hρ : Law ρ) (hw : WickLaw ρ) {J₁ J₂ : ℝ≥0} (h : J₁ < J₂) {X : ℝ} (X0 : 0 < X) (ne : (up i V).Nonempty)
    (hX : X * #(up i V) ≤ SM ρ J₁ (up i V)) (big : 64 * l ≤ X * (J₂ - J₁)) : 3 * X * #(up i V) ≤ SM ρ J₂ V := by
  by_contra q
  push Not at q
  set N : ℝ := (#(up i V) : ℝ) with hN
  have N0 : 0 < N := Nat.cast_pos.2 (card_pos.2 ne)
  have l0 : (0 : ℝ) < l := by exact_mod_cast l1
  have h' : (J₁ : ℝ) < J₂ := by exact_mod_cast h
  have key : ∀ J : ℝ≥0, J₁ ≤ J → J ≤ J₂ → YY ρ i V J < X * N / 2 ∧ ∃ D, HasDerivAt (YY ρ i V) D J ∧ X ^ 2 * N / (128 * l) ≤ D := fun J a b => by
    have s := SM_split (ρ := ρ) S hρ J
    have m := SM_mono hρ b (subset_refl V)
    have p : X * N ≤ ∑ u ∈ up i V, RT ρ J i V u := by
      refine hX.trans ((SM_mono hρ a (subset_refl _)).trans ?_)
      exact sum_le_sum fun u _ => sum_le_sum fun y _ => Spin.gV_mono hρ fl_nonneg (filter_subset _ _) u y
    rw [YY_eq]
    refine ⟨by linarith, ?_⟩
    obtain ⟨D, d1, d2⟩ := half_deriv S l1 hρ hw J
    refine ⟨D, d1, ?_⟩
    have g : X * N / 2 ≤ ∑ u ∈ up i V, RT ρ J i V u - ∑ u ∈ up i V, RB ρ J i V u := by linarith
    have g2 := (pow_le_pow_left₀ (by positivity) g 2).trans d2
    rw [div_le_iff₀ (by positivity)]
    have : N * (X ^ 2 * N) ≤ N * (D * (128 * l)) := by nlinarith
    exact le_of_mul_le_mul_left this N0
  have key' : ∀ s ∈ Set.Icc (J₁ : ℝ) J₂, ∃ J : ℝ≥0, (J : ℝ) = s ∧ J₁ ≤ J ∧ J ≤ J₂ := fun s hs =>
    ⟨⟨s, J₁.2.trans hs.1⟩, rfl, hs.1, hs.2⟩
  have mv := (convex_Icc (J₁ : ℝ) J₂).mul_sub_le_image_sub_of_le_deriv (f := YY ρ i V) (C := X ^ 2 * N / (128 * l))
    (fun s hs => by
      obtain ⟨J, rfl, a, b⟩ := key' s hs
      obtain ⟨D, d, _⟩ := (key J a b).2
      exact d.continuousAt.continuousWithinAt)
    (fun s hs => by
      obtain ⟨J, rfl, a, b⟩ := key' s (interior_subset hs)
      obtain ⟨D, d, _⟩ := (key J a b).2
      exact d.differentiableAt.differentiableWithinAt)
    (fun s hs => by
      obtain ⟨J, rfl, a, b⟩ := key' s (interior_subset hs)
      obtain ⟨D, d, k⟩ := (key J a b).2
      rw [d.deriv]; exact k) J₁ (Set.left_mem_Icc.2 h'.le) J₂ (Set.right_mem_Icc.2 h'.le) h'.le
  have y2 := (key J₂ h.le le_rfl).1
  have y1 : 0 ≤ YY ρ i V J₁ := by rw [YY_eq]; exact sum_nonneg fun u _ => sum_nonneg fun y _ => Spin.gV_nonneg hρ fl_nonneg _ _ _
  have f : X * N / 2 ≤ X ^ 2 * N / (128 * l) * (J₂ - J₁) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    have := mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ X * N * 2)
    linarith
  linarith

end DSTriviality.Flat
