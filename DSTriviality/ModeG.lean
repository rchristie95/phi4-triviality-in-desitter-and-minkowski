module

public import DSTriviality.LowMode

/-!
# The two-point function and the lowest mode

`G` belongs to a model with the additional mass term `a`, and an additional coupling `β/V` of the lowest mode `u` to itself.  All bounds use the walk inequalities only.
`g_le`, `tot_le`: `G ≤ G₀ + 3 G₀² + C(1 + T)`, `T = ∑∑ m m G`, and `T ≤ C (1 + (u, G u))`.  `del_le`: the error of the walk inequality.
`gam1`: the projection `γ` of `G` off `u` is bounded in `L¹`.  `trace`: its trace is known up to a bounded error.
-/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.Light1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(u G)(y)`. -/
def ug (m u : ι → ℝ) (G : ι → ι → ℝ) (y : ι) : ℝ := ∑ x, m x * (u x * G x y)
/-- `(u, G u)`. -/
def uu (m u : ι → ℝ) (G : ι → ι → ℝ) : ℝ := ∑ y, m y * (u y * ug m u G y)
/-- `∑ G(·, y)`. -/
def br (m : ι → ℝ) (G : ι → ι → ℝ) (y : ι) : ℝ := ∑ x, m x * G x y
/-- `∑∑ G`. -/
def tt (m : ι → ℝ) (G : ι → ι → ℝ) : ℝ := ∑ y, m y * br m G y
/-- `G₀ v G`. -/
noncomputable def vt (m u : ι → ℝ) (G0 G : ι → ι → ℝ) (θ a β : ℝ) (x y : ι) : ℝ := a * Propagator.cmp m G0 G x y + β / (∑ x, m x) * θ * u x * ug m u G y

/-- What is used about the model. -/
structure Mod (m u : ι → ℝ) (G0 G : ι → ι → ℝ) (θ lam a β : ℝ) : Prop where
  l0 : 0 ≤ lam
  a0 : 0 ≤ a
  a3 : a ≤ 3
  β0 : 0 ≤ β
  β1 : β ≤ 1
  p : ∀ x y, 0 ≤ G x y
  s : ∀ x y, G x y = G y x
  sl : ∀ x y, G x y ≤ G0 x y + vt m u G0 G θ a β x y
  d : ∀ x y, G0 x y + vt m u G0 G θ a β x y - G x y ≤ lam * ∑ w, m w * (G0 x w * vt m u G0 G θ a β w w * (G0 w y + vt m u G0 G θ a β w y + 2 * G w y))

/-- The defect. -/
noncomputable def del (m u : ι → ℝ) (G0 G : ι → ι → ℝ) (θ a β : ℝ) (x y : ι) : ℝ := G0 x y + vt m u G0 G θ a β x y - G x y

/-- `γ`, the projection of `G` off the lowest mode. -/
noncomputable def gam (m u : ι → ℝ) (G : ι → ι → ℝ) (x y : ι) : ℝ := G x y - u x * ug m u G y / ∑ x, m x

/-! ### Constants -/
section const
variable (B κ c V1 V2 : ℝ)
noncomputable def kk : ℝ := 27 * B + 13 * Cu B V2 ^ 2 / V1
noncomputable def kb : ℝ := 4 + 9 * B * V2 + kk B V1 V2
noncomputable def kg : ℝ := 9 * B + kk B V1 V2 * kb B V1 V2
noncomputable def kv : ℝ := 9 * B + 3 * kg B V1 V2 + Cu B V2 ^ 2 * kb B V1 V2 / V1
noncomputable def kw : ℝ := 9 * B + kv B V1 V2 + 2 * kg B V1 V2
noncomputable def kd : ℝ := (3 + kv B V1 V2) * (3 + kw B V1 V2)
noncomputable def kT : ℝ := 32 / (c * V1) ^ 2 + (4 + 9 * B * V2)
noncomputable def kr : ℝ := (1 + Cu B V2 ^ 2 * V2 / V1) * (V2 + kd B V1 V2 * (V2 + V2 ^ 2))
noncomputable def kX : ℝ := 9 * (B * V2 + 1) + kd B V1 V2 * (V2 + 3 * (B + 1) * V2 + 9 * (B + 1) * V2 + 13 * Cu B V2 ^ 2 / V1 * (V2 + V2 ^ 2)) + 27 * B * (CI B κ V2 * kr B V1 V2)
end const

variable {m : ι → ℝ} {G0 G : ι → ι → ℝ} {ρ : ι → ℝ} {A : Finset ι} {e B κ c V1 V2 : ℝ} {u : ι → ℝ} {θ lam a β X : ℝ}

/-- All data together. -/
structure Sys (m : ι → ℝ) (G0 G : ι → ι → ℝ) (ρ : ι → ℝ) (A : Finset ι) (e B κ c V1 V2 : ℝ) (u : ι → ℝ) (θ lam a β X : ℝ) : Prop where
  L : Low m G0 ρ A e B κ c V1 V2
  M : Mode m G0 A e B κ c V1 V2 u θ
  D : Mod m u G0 G θ lam a β
  e1 : e ≤ 1 / 2
  X0 : 0 ≤ X
  dg : ∀ w, Propagator.cmp m G0 G0 w w ≤ X

namespace Sys
variable (S : Sys m G0 G ρ A e B κ c V1 V2 u θ lam a β X)
include S

lemma kk0 : 0 ≤ kk B V1 V2 := by have := S.L.B0; have := S.L.v0; unfold kk; positivity
lemma kb0 : 0 ≤ kb B V1 V2 := by have := S.L.B0; have := S.L.V20; have := S.kk0; unfold kb; positivity
lemma kg0 : 0 ≤ kg B V1 V2 := by have := S.L.B0; have := S.kk0; have := S.kb0; unfold kg; positivity
lemma kv0 : 0 ≤ kv B V1 V2 := by have := S.L.B0; have := S.kg0; have := S.kb0; have := S.L.v0; unfold kv; positivity
lemma kw0 : 0 ≤ kw B V1 V2 := by have := S.L.B0; have := S.kg0; have := S.kv0; unfold kw; positivity
lemma kd0 : 0 ≤ kd B V1 V2 := by have := S.kv0; have := S.kw0; unfold kd; positivity

lemma θ0 : 0 ≤ θ := by have := S.M.t1; have := S.e1; linarith
lemma θ1 : θ ≤ 1 := by have := S.M.t2; have := S.e1; linarith
lemma up (x : ι) : ∑ z, m z * G0 x z ≤ 1 := S.L.up1 (by have := S.e1; linarith) x
lemma m0 (x : ι) : 0 ≤ m x := (S.L.m0 x).le
lemma br0 (y : ι) : 0 ≤ br m G y := sum_nonneg fun x _ => mul_nonneg (S.m0 x) (S.D.p x y)
lemma T0 : 0 ≤ tt m G := sum_nonneg fun y _ => mul_nonneg (S.m0 y) (S.br0 y)
lemma ug0 (y : ι) : 0 ≤ ug m u G y := sum_nonneg fun x _ => mul_nonneg (S.m0 x) (mul_nonneg (S.M.u0 x) (S.D.p x y))
lemma ug_le (y : ι) : ug m u G y ≤ Cu B V2 * br m G y := by
  unfold ug br; rw [mul_sum]
  exact sum_le_sum fun x _ => by have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (S.M.bd x) (S.D.p x y)) (S.m0 x); linarith

lemma c2 (x y : ι) : 0 ≤ Propagator.cmp m G0 G0 x y := sum_nonneg fun z _ => mul_nonneg (S.m0 z) (mul_nonneg (S.L.p0 _ _) (S.L.p0 _ _))
lemma c3 (x y : ι) : 0 ≤ Propagator.cmp m G0 (Propagator.cmp m G0 G0) x y := sum_nonneg fun z _ => mul_nonneg (S.m0 z) (mul_nonneg (S.L.p0 _ _) (S.c2 _ _))

/-- Rows of `G₀²`. -/
lemma up2 (x : ι) : ∑ y, m y * Propagator.cmp m G0 G0 x y ≤ 1 := by
  have : ∑ y, m y * Propagator.cmp m G0 G0 x y = ∑ z, m z * (G0 x z * ∑ y, m y * G0 z y) := by
    unfold Propagator.cmp; simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [this]
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (S.up z) (S.L.p0 x z)) (S.m0 z)).trans ?_
  simpa only [mul_one] using S.up x

lemma c2s (x y : ι) : Propagator.cmp m G0 G0 x y = Propagator.cmp m G0 G0 y x := sum_congr rfl fun z _ => by rw [S.L.s0 x z, S.L.s0 z y]; ring

lemma beV : 0 ≤ β / ∑ x, m x ∧ β / ∑ x, m x ≤ 1 / V1 :=
  ⟨div_nonneg S.D.β0 S.L.V0.le, div_le_div₀ zero_le_one S.D.β1 S.L.v0 S.L.vol1⟩

/-- The part of the lowest mode in `vt`. -/
lemma lo_le (x y : ι) : 0 ≤ β / (∑ x, m x) * θ * u x * ug m u G y ∧ β / (∑ x, m x) * θ * u x * ug m u G y ≤ Cu B V2 ^ 2 / V1 * br m G y := by
  obtain ⟨b0, b1⟩ := S.beV
  have C0 := S.L.Cu0; have v0 := S.L.v0; have t0 := S.θ0; have u0 := S.M.u0 x; have g0 := S.ug0 y
  refine ⟨by positivity, ?_⟩
  calc _ ≤ 1 / V1 * 1 * Cu B V2 * (Cu B V2 * br m G y) := by
        gcongr
        · exact S.θ1
        · exact S.M.bd x
        · exact S.ug_le y
    _ = _ := by ring

/-- `G₀` applied to `G`, three times. -/
lemma g_br (x y : ι) : G x y ≤ G0 x y + 3 * Propagator.cmp m G0 G0 x y + 9 * B + kk B V1 V2 * br m G y := by
  have m0 := S.m0; have p0 := S.L.p0; have a0 := S.D.a0; have a3 := S.D.a3; have B0 := S.L.B0; have C0 := S.L.Cu0; have v0 := S.L.v0
  set E := Cu B V2 ^ 2 / V1 * br m G y with hE
  have E0 : 0 ≤ E := mul_nonneg (by positivity) (S.br0 y)
  have s1 : ∀ x, G x y ≤ G0 x y + E + 3 * Propagator.cmp m G0 G x y := fun x => by
    have h := S.D.sl x y
    unfold vt at h
    have h1 := (S.lo_le x y).2
    have h2 : 0 ≤ Propagator.cmp m G0 G x y := sum_nonneg fun z _ => mul_nonneg (m0 z) (mul_nonneg (p0 _ _) (S.D.p _ _))
    have := mul_le_mul_of_nonneg_right a3 h2
    linarith
  have st : ∀ {F : ι → ι → ℝ}, (∀ x z, 0 ≤ F x z) → ∀ x, Propagator.cmp m F G x y ≤ Propagator.cmp m F G0 x y + E * (∑ z, m z * F x z) + 3 * Propagator.cmp m (Propagator.cmp m F G0) G x y := fun {F} F0 x => by
    rw [← Propagator.cmp_assoc]
    unfold Propagator.cmp at s1 ⊢
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s1 z) (F0 x z)) (m0 z)
    linarith
  have h1 := st p0 x
  have h2 := st (fun x z => S.c2 x z) x
  have h3 : Propagator.cmp m (Propagator.cmp m (Propagator.cmp m G0 G0) G0) G x y ≤ B * br m G y := by
    unfold br; rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have t := S.L.three x z
    rw [Propagator.cmp_assoc] at t
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (S.D.p z y)) (m0 z)
    linarith
  have h4 := S.L.three x y
  rw [Propagator.cmp_assoc] at h4
  have h5 := mul_le_mul_of_nonneg_left (S.up x) E0
  have h6 := mul_le_mul_of_nonneg_left (S.up2 x) E0
  have h0 := s1 x
  have k : kk B V1 V2 * br m G y = 27 * (B * br m G y) + 13 * E := by rw [hE]; unfold kk; ring
  rw [k]; linarith

lemma br_le (y : ι) : br m G y ≤ 4 + 9 * B * V2 + kk B V1 V2 * tt m G := by
  have m0 := S.m0
  have h : br m G y ≤ ∑ x, m x * (G0 y x + 3 * Propagator.cmp m G0 G0 y x + 9 * B + kk B V1 V2 * br m G x) := by
    unfold br
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (m0 x)
    rw [S.D.s]; exact S.g_br y x
  refine h.trans ?_
  have e1 : ∑ x, m x * (G0 y x + 3 * Propagator.cmp m G0 G0 y x + 9 * B + kk B V1 V2 * br m G x)
      = ∑ x, m x * G0 y x + 3 * ∑ x, m x * Propagator.cmp m G0 G0 y x + 9 * B * ∑ x, m x + kk B V1 V2 * tt m G := by
    unfold tt; simp only [mul_sum]; rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e1]
  have := S.up y; have := S.up2 y
  have := mul_le_mul_of_nonneg_left S.L.vol2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) S.L.B0)
  linarith

lemma br_P (y : ι) : br m G y ≤ kb B V1 V2 * (1 + tt m G) := by
  have h := S.br_le y; have := S.T0; have := S.kk0
  have : 0 ≤ (4 + 9 * B * V2) * tt m G := mul_nonneg (by have := S.L.B0; have := S.L.V20; positivity) S.T0
  unfold kb; linarith

/-- **The bound for `G`.** -/
lemma g_le (x y : ι) : G x y ≤ G0 x y + 3 * Propagator.cmp m G0 G0 x y + kg B V1 V2 * (1 + tt m G) := by
  have h := S.g_br x y
  have h2 := mul_le_mul_of_nonneg_left (S.br_P y) S.kk0
  have := mul_nonneg S.L.B0 S.T0
  unfold kg; linarith

/-- **The sum of `G` is controlled by the lowest mode.** -/
lemma tot_le (h1 : 4 * e * V2 * (1 + kk B V1 V2) ≤ 1) : tt m G ≤ kT B c V1 V2 * (1 + uu m u G) := by
  have m0 := S.m0; have T0 := S.T0; have e0 := S.L.e0; have V20 := S.L.V20; have B0 := S.L.B0; have k0 := S.kk0
  set q := c * V1 / 4 with hq
  have q0 : 0 < q := by have := S.L.c0; have := S.L.v0; positivity
  set b := 4 + 9 * B * V2 with hb
  have b0 : 0 ≤ b := by positivity
  have uu0 : 0 ≤ uu m u G := sum_nonneg fun y _ => mul_nonneg (m0 y) (mul_nonneg (S.M.u0 y) (S.ug0 y))
  have g : ∀ y, ∑ x ∈ univ.filter (· ∉ A), m x * G x y ≤ br m G y := fun y => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => mul_nonneg (m0 x) (S.D.p x y)
  have spl : tt m G ≤ q⁻¹ ^ 2 * uu m u G + 2 * ∑ x ∈ univ.filter (· ∉ A), m x * br m G x := by
    have e2 : ∑ x ∈ univ.filter (· ∉ A), m x * br m G x = ∑ y, m y * ∑ x, (if x ∉ A then m x * G x y else 0) := by
      unfold br; rw [sum_filter]
      have : ∀ x, (if x ∉ A then m x * ∑ y, m y * G y x else 0) = ∑ y, m y * (if x ∉ A then m x * G x y else 0) := fun x => by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp only [hx, not_false_eq_true, if_true]
          rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [S.D.s y x]; ring
      simp only [this]; rw [sum_comm]; exact sum_congr rfl fun _ _ => by rw [mul_sum]
    have e3 : ∑ x ∈ univ.filter (· ∉ A), m x * br m G x = ∑ y, m y * ∑ x, (if y ∉ A then m x * G x y else 0) := by
      unfold br; rw [sum_filter]
      exact sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [two_mul, ← add_assoc]
    nth_rewrite 1 [e2]
    rw [e3]
    unfold tt uu br ug
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have : q⁻¹ ^ 2 * (m y * (u y * ∑ x, m x * (u x * G x y))) = m y * (q⁻¹ ^ 2 * (u y * ∑ x, m x * (u x * G x y))) := by ring
    rw [this, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (m0 y)
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have p := mul_nonneg (m0 x) (S.D.p x y)
    have w : 0 ≤ q⁻¹ ^ 2 * (u y * (m x * (u x * G x y))) := by have := S.M.u0 y; have := S.M.u0 x; have := m0 x; have := S.D.p x y; positivity
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · rw [ite_eq_right (not_not.2 hx), ite_eq_right (not_not.2 hy), add_zero, add_zero]
        have h1 : 1 ≤ q⁻¹ * u y := by rw [inv_mul_eq_div, le_div_iff₀ q0, one_mul]; exact S.M.low y hy
        have h2 : 1 ≤ q⁻¹ * u x := by rw [inv_mul_eq_div, le_div_iff₀ q0, one_mul]; exact S.M.low x hx
        have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le h1 h2) p
        linarith
      · rw [ite_eq_right (not_not.2 hx), ite_eq_left hy]; linarith
    · rw [ite_eq_left hx]; split_ifs <;> linarith
  have o : ∑ x ∈ univ.filter (· ∉ A), m x * br m G x ≤ e * V2 * (b + kk B V1 V2 * tt m G) := by
    calc _ ≤ ∑ x ∈ univ.filter (· ∉ A), m x * (b + kk B V1 V2 * tt m G) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (S.br_le x) (m0 x)
      _ = (∑ x ∈ univ.filter (· ∉ A), m x) * (b + kk B V1 V2 * tt m G) := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right S.L.out (by positivity)
  have eV : 0 ≤ e * V2 := by positivity
  have h2 : 4 * (e * V2) ≤ 1 := by have := mul_nonneg eV k0; linarith
  have h3 : 4 * (e * V2 * kk B V1 V2) ≤ 1 := by linarith
  have h4 := mul_le_mul_of_nonneg_right h2 b0
  have h5 := mul_le_mul_of_nonneg_right h3 T0
  have k : kT B c V1 V2 = 2 * q⁻¹ ^ 2 + b := by unfold kT; rw [hq, hb]; have := S.L.c0; have := S.L.v0; field_simp; norm_num
  have : 0 ≤ 2 * q⁻¹ ^ 2 := by positivity
  have := mul_nonneg b0 uu0
  rw [k]; nlinarith

lemma uu_le : uu m u G ≤ Cu B V2 ^ 2 * tt m G := by
  unfold uu tt; rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h := mul_le_mul (S.M.bd y) (S.ug_le y) (S.ug0 y) S.L.Cu0
  have := mul_le_mul_of_nonneg_left h (S.m0 y)
  linarith

lemma P1 : 1 ≤ 1 + tt m G := by linarith [S.T0]

lemma c0G (x y : ι) : 0 ≤ Propagator.cmp m G0 G x y ∧ Propagator.cmp m G0 G x y ≤ Propagator.cmp m G0 G0 x y + (3 * B + kg B V1 V2) * (1 + tt m G) := by
  have m0 := S.m0; have p0 := S.L.p0
  refine ⟨sum_nonneg fun z _ => mul_nonneg (m0 z) (mul_nonneg (p0 _ _) (S.D.p _ _)), ?_⟩
  have h : Propagator.cmp m G0 G x y ≤ Propagator.cmp m G0 G0 x y + 3 * Propagator.cmp m G0 (Propagator.cmp m G0 G0) x y + kg B V1 V2 * (1 + tt m G) * ∑ z, m z * G0 x z := by
    rw [mul_sum]
    unfold Propagator.cmp
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (S.g_le z y) (p0 x z)) (m0 z)
    unfold Propagator.cmp at this
    linarith
  have h3 := S.L.three x y
  have h4 := mul_le_mul_of_nonneg_left (S.up x) (mul_nonneg S.kg0 (zero_le_one.trans S.P1))
  have := mul_nonneg S.L.B0 S.T0
  linarith

lemma vt_le (x y : ι) : 0 ≤ vt m u G0 G θ a β x y ∧ vt m u G0 G θ a β x y ≤ 3 * Propagator.cmp m G0 G0 x y + kv B V1 V2 * (1 + tt m G) := by
  obtain ⟨h1, h2⟩ := S.c0G x y
  obtain ⟨h3, h4⟩ := S.lo_le x y
  have a0 := S.D.a0; have v0 := S.L.v0
  refine ⟨add_nonneg (mul_nonneg a0 h1) h3, ?_⟩
  unfold vt
  have h5 := mul_le_mul_of_nonneg_right S.D.a3 h1
  have h6 := mul_le_mul_of_nonneg_left (S.br_P y) (by positivity : 0 ≤ Cu B V2 ^ 2 / V1)
  have : kv B V1 V2 * (1 + tt m G) = 3 * ((3 * B + kg B V1 V2) * (1 + tt m G)) + Cu B V2 ^ 2 / V1 * (kb B V1 V2 * (1 + tt m G)) := by unfold kv; ring
  rw [this]; linarith

/-- **The defect.** -/
lemma del_le (x y : ι) : 0 ≤ del m u G0 G θ a β x y ∧ del m u G0 G θ a β x y ≤ kd B V1 V2 * (lam * (X + (1 + tt m G))) * (Propagator.cmp m G0 G0 x y + (1 + tt m G)) := by
  have m0 := S.m0; have p0 := S.L.p0; have l0 := S.D.l0; have X0 := S.X0; have P1 := S.P1; have kv0 := S.kv0; have kg0 := S.kg0; have kw0 := S.kw0; have B0 := S.L.B0
  refine ⟨by unfold del; linarith [S.D.sl x y], (S.D.d x y).trans ?_⟩
  set P := 1 + tt m G with hP
  have P0 : 0 ≤ P := zero_le_one.trans P1
  have hh : ∀ w, vt m u G0 G θ a β w w ≤ (3 + kv B V1 V2) * (X + P) := fun w => by
    have h := (S.vt_le w w).2; have := S.dg w; have := mul_nonneg kv0 X0
    linarith
  have hw : ∀ w, G0 w y + vt m u G0 G θ a β w y + 2 * G w y ≤ 3 * G0 w y + 9 * Propagator.cmp m G0 G0 w y + (kv B V1 V2 + 2 * kg B V1 V2) * P := fun w => by
    have h1 := (S.vt_le w y).2; have h2 := S.g_le w y; linarith
  have s : ∑ w, m w * (G0 x w * vt m u G0 G θ a β w w * (G0 w y + vt m u G0 G θ a β w y + 2 * G w y))
      ≤ (3 + kv B V1 V2) * (X + P) * (3 * Propagator.cmp m G0 G0 x y + 9 * Propagator.cmp m G0 (Propagator.cmp m G0 G0) x y + (kv B V1 V2 + 2 * kg B V1 V2) * P * ∑ w, m w * G0 x w) := by
    have e1 : (3 + kv B V1 V2) * (X + P) * (3 * Propagator.cmp m G0 G0 x y + 9 * Propagator.cmp m G0 (Propagator.cmp m G0 G0) x y + (kv B V1 V2 + 2 * kg B V1 V2) * P * ∑ w, m w * G0 x w)
        = ∑ w, m w * (G0 x w * ((3 + kv B V1 V2) * (X + P)) * (3 * G0 w y + 9 * Propagator.cmp m G0 G0 w y + (kv B V1 V2 + 2 * kg B V1 V2) * P)) := by
      have : 3 * Propagator.cmp m G0 G0 x y + 9 * Propagator.cmp m G0 (Propagator.cmp m G0 G0) x y + (kv B V1 V2 + 2 * kg B V1 V2) * P * ∑ w, m w * G0 x w
          = ∑ w, m w * (G0 x w * (3 * G0 w y + 9 * Propagator.cmp m G0 G0 w y + (kv B V1 V2 + 2 * kg B V1 V2) * P)) := by
        rw [mul_sum]; nth_rewrite 1 [Propagator.cmp]; nth_rewrite 1 [Propagator.cmp]
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [e1]
    refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (m0 w)
    have w1 := (S.vt_le w y).1; have w2 := S.D.p w y; have w3 := p0 w y
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hh w) (p0 x w)) (hw w) (by linarith) (mul_nonneg (p0 x w) (by positivity))
  have t : 3 * Propagator.cmp m G0 G0 x y + 9 * Propagator.cmp m G0 (Propagator.cmp m G0 G0) x y + (kv B V1 V2 + 2 * kg B V1 V2) * P * ∑ w, m w * G0 x w ≤ (3 + kw B V1 V2) * (Propagator.cmp m G0 G0 x y + P) := by
    have h1 := S.L.three x y
    have h2 := mul_le_mul_of_nonneg_left (S.up x) (by positivity : 0 ≤ (kv B V1 V2 + 2 * kg B V1 V2) * P)
    have h3 := S.c2 x y
    have h4 := mul_nonneg kw0 h3
    have h5 : 9 * B ≤ 9 * B * P := le_mul_of_one_le_right (by positivity) P1
    have : kw B V1 V2 * P = 9 * B * P + (kv B V1 V2 + 2 * kg B V1 V2) * P := by unfold kw; ring
    linarith
  calc _ ≤ lam * ((3 + kv B V1 V2) * (X + P) * ((3 + kw B V1 V2) * (Propagator.cmp m G0 G0 x y + P))) := mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left t (by positivity))) l0
    _ = _ := by unfold kd; ring

/-- The size of the errors. -/
lemma sums : ∑ y, m y * ∑ x, m x * del m u G0 G θ a β x y ≤ kd B V1 V2 * (V2 + V2 ^ 2) * (lam * (X + (1 + tt m G)) * (1 + tt m G)) ∧
    ∑ x, m x * del m u G0 G θ a β x x ≤ kd B V1 V2 * V2 * (lam * (X + (1 + tt m G)) ^ 2) ∧
    ∑ x, m x * ∑ z, m z * (G0 x z * del m u G0 G θ a β z x) ≤ kd B V1 V2 * ((B + 1) * V2) * (lam * (X + (1 + tt m G)) ^ 2) ∧
    ∑ x, m x * ∑ z, m z * (Propagator.cmp m G0 G0 x z * del m u G0 G θ a β z x) ≤ kd B V1 V2 * ((B + 1) * V2) * (lam * (X + (1 + tt m G)) ^ 2) := by
  have m0 := S.m0; have p0 := S.L.p0; have l0 := S.D.l0; have X0 := S.X0; have P1 := S.P1; have k0 := S.kd0; have B0 := S.L.B0; have V20 := S.L.V20
  set P := 1 + tt m G with hP
  have P0 : 0 ≤ P := zero_le_one.trans P1
  set K := kd B V1 V2 * (lam * (X + P)) with hK
  have K0 : 0 ≤ K := by positivity
  have h := fun x y => (S.del_le x y).2
  have v2 := S.L.vol2
  have V0 : 0 ≤ ∑ x, m x := sum_nonneg fun x _ => m0 x
  have rw1 : ∀ {F : ι → ι → ℝ} {b : ℝ}, (∀ x z, 0 ≤ F x z) → (∀ x, ∑ z, m z * F x z ≤ 1) → (∀ x, ∑ z, m z * (F x z * Propagator.cmp m G0 G0 z x) ≤ b) → 0 ≤ b →
      ∑ x, m x * ∑ z, m z * (F x z * del m u G0 G θ a β z x) ≤ K * ((b + P) * V2) := fun {F b} F0 F1 F2 b0 => by
    calc _ ≤ ∑ x, m x * (K * (b + P)) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (m0 x)
          calc _ ≤ ∑ z, m z * (F x z * (K * (Propagator.cmp m G0 G0 z x + P))) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z x) (F0 x z)) (m0 z)
            _ = K * (∑ z, m z * (F x z * Propagator.cmp m G0 G0 z x) + P * ∑ z, m z * F x z) := by rw [mul_sum, ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by ring
            _ ≤ _ := by have := mul_le_mul_of_nonneg_left (F1 x) P0; have := F2 x; exact mul_le_mul_of_nonneg_left (by linarith) K0
      _ = K * (b + P) * ∑ x, m x := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ K * (b + P) * V2 := mul_le_mul_of_nonneg_left v2 (by positivity)
      _ = _ := by ring
  have fin : K * ((B + P) * V2) ≤ kd B V1 V2 * ((B + 1) * V2) * (lam * (X + P) ^ 2) := by
    have : (B + P) ≤ (B + 1) * (X + P) := by nlinarith [mul_nonneg B0 X0, mul_nonneg B0 (sub_nonneg.2 P1)]
    calc K * ((B + P) * V2) ≤ K * ((B + 1) * (X + P) * V2) := by gcongr
      _ = _ := by rw [hK]; ring
  refine ⟨?_, ?_, (rw1 p0 S.up (fun x => S.L.three x x) B0).trans fin, (rw1 S.c2 S.up2 (fun x => ?_) B0).trans fin⟩
  · calc _ ≤ ∑ y, m y * (K * (1 + V2 * P)) := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (m0 y)
          calc _ ≤ ∑ x, m x * (K * (Propagator.cmp m G0 G0 x y + P)) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x y) (m0 x)
            _ = K * (∑ x, m x * Propagator.cmp m G0 G0 y x + (∑ x, m x) * P) := by
              rw [sum_mul, ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun x _ => by rw [S.c2s y x]; ring
            _ ≤ _ := by have := mul_le_mul_of_nonneg_right v2 P0; have := S.up2 y; exact mul_le_mul_of_nonneg_left (by linarith) K0
      _ = K * (1 + V2 * P) * ∑ y, m y := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ K * ((1 + V2) * P) * V2 := by gcongr; nlinarith
      _ = _ := by rw [hK]; ring
  · calc _ ≤ ∑ x, m x * (K * (X + P)) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ((h x x).trans (mul_le_mul_of_nonneg_left (by linarith [S.dg x]) K0)) (m0 x)
      _ = K * (X + P) * ∑ x, m x := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ K * (X + P) * V2 := mul_le_mul_of_nonneg_left v2 (by positivity)
      _ = _ := by rw [hK]; ring
  · change Propagator.cmp m (Propagator.cmp m G0 G0) (Propagator.cmp m G0 G0) x x ≤ B
    rw [Propagator.cmp_assoc]
    calc _ ≤ ∑ z, m z * (B * G0 x z) := sum_le_sum fun z _ => by
          have t := S.L.three x z
          rw [Propagator.cmp_assoc] at t
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (p0 z x)) (m0 z)
          rw [S.L.s0 z x] at this ⊢
          linarith
      _ = B * ∑ z, m z * G0 x z := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (S.up x) B0
      _ = B := mul_one B

/-! ### The projection off the lowest mode -/

lemma tr_sym {F : ι → ι → ℝ} (H : ι → ι → ℝ) : ∑ x, m x * ∑ z, m z * (F x z * H z x) = ∑ x, m x * Propagator.cmp m F H x x := rfl

/-- `(u, δ)(y)`. -/
lemma udel (y : ι) : ug m u (del m u G0 G θ a β) y = θ * u y + ((a + β) * θ - 1) * ug m u G y := by
  have e1 : ug m u G0 y = θ * u y := by
    rw [← S.M.eig y]; unfold ug ap; exact sum_congr rfl fun z _ => by rw [S.L.s0 z y]; ring
  have e2 : ug m u (Propagator.cmp m G0 G) y = θ * ug m u G y := by
    have := ap_symm (m := m) S.L.s0 u fun x => G x y
    have h : ug m u (Propagator.cmp m G0 G) y = ∑ x, m x * (u x * ap m G0 (fun x => G x y) x) := rfl
    rw [h, this]; unfold ug; rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [S.M.eig x]; ring
  have V0 := S.L.V0.ne'
  have e3 : ug m u (del m u G0 G θ a β) y = ug m u G0 y + a * ug m u (Propagator.cmp m G0 G) y + β / (∑ x, m x) * θ * ug m u G y * ∑ x, m x * u x ^ 2 - ug m u G y := by
    have gen : ∀ k g : ℝ, ∑ x, m x * (u x * (G0 x y + (a * Propagator.cmp m G0 G x y + k * u x * g) - G x y)) = ug m u G0 y + a * ug m u (Propagator.cmp m G0 G) y + k * g * ∑ x, m x * u x ^ 2 - ug m u G y := fun k g => by
      unfold ug
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    exact gen _ _
  rw [e3, e1, e2, S.M.nrm]; field_simp; ring

/-- **The Ward identity for the lowest mode.** -/
lemma ward : uu m u (del m u G0 G θ a β) = θ * (∑ x, m x) + ((a + β) * θ - 1) * uu m u G := by
  unfold uu
  simp only [S.udel]
  rw [← S.M.nrm, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma uu_del : 0 ≤ uu m u (del m u G0 G θ a β) ∧ uu m u (del m u G0 G θ a β) ≤ Cu B V2 ^ 2 * ∑ y, m y * ∑ x, m x * del m u G0 G θ a β x y := by
  have m0 := S.m0; have u0 := S.M.u0
  refine ⟨sum_nonneg fun y _ => mul_nonneg (m0 y) (mul_nonneg (u0 y) (sum_nonneg fun x _ => mul_nonneg (m0 x) (mul_nonneg (u0 x) (S.del_le x y).1))), ?_⟩
  unfold uu ug; rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h1 : ∑ x, m x * (u x * del m u G0 G θ a β x y) ≤ Cu B V2 * ∑ x, m x * del m u G0 G θ a β x y := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => by have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (S.M.bd x) (S.del_le x y).1) (m0 x); linarith
  have h2 := mul_le_mul (S.M.bd y) h1 (sum_nonneg fun x _ => mul_nonneg (m0 x) (mul_nonneg (u0 x) (S.del_le x y).1)) S.L.Cu0
  have := mul_le_mul_of_nonneg_left h2 (m0 y)
  linarith

/-- The right side of the equation for `γ`. -/
noncomputable def rr (_ : Sys m G0 G ρ A e B κ c V1 V2 u θ lam a β X) (x y : ι) : ℝ := G0 x y - del m u G0 G θ a β x y - u x * (θ * u y - ug m u (del m u G0 G θ a β) y) / ∑ x, m x

lemma gam_eq (x y : ι) : gam m u G x y - a * ap m G0 (fun z => gam m u G z y) x = S.rr x y := by
  have V0 := S.L.V0.ne'
  have e : ap m G0 (fun z => gam m u G z y) x = Propagator.cmp m G0 G x y - θ * u x * ug m u G y / ∑ x, m x := by
    have : (fun z => gam m u G z y) = fun z => G z y - ug m u G y / (∑ x, m x) * u z := by ext z; unfold gam; ring
    rw [this, ap_sub, ap_smul, S.M.eig]
    have : ap m G0 (fun z => G z y) x = Propagator.cmp m G0 G x y := rfl
    rw [this]; ring
  rw [e]
  unfold rr
  rw [S.udel]; unfold gam del vt; field_simp; ring

lemma gam_orth (y : ι) : ∑ x, m x * (u x * gam m u G x y) = 0 := by
  have V0 := S.L.V0.ne'
  have : ∑ x, m x * (u x * gam m u G x y) = ug m u G y - ug m u G y / (∑ x, m x) * ∑ x, m x * u x ^ 2 := by
    have gen : ∀ g V : ℝ, ∑ x, m x * (u x * (G x y - u x * g / V)) = ug m u G y - g / V * ∑ x, m x * u x ^ 2 := fun g V => by
      unfold ug; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    exact gen _ _
  rw [this, S.M.nrm, div_mul_cancel₀ _ V0, sub_self]

/-- What makes `inv` applicable. -/
def _root_.DSTriviality.Light1.Sm (B κ V1 V2 e a : ℝ) : Prop := κ * |a - 2| + 27 * B * (κ * (e * V2) + Eu B κ V1 V2 * e) ≤ 1 / 2

lemma rr_le : ∑ y, m y * L1 m (fun x => S.rr x y) ≤ kr B V1 V2 * (1 + lam * (X + (1 + tt m G)) ^ 2) := by
  have m0 := S.m0; have p0 := S.L.p0; have V0 := S.L.V0; have C0 := S.L.Cu0; have v0 := S.L.v0; have V20 := S.L.V20; have kd0 := S.kd0; have l0 := S.D.l0; have P1 := S.P1; have X0 := S.X0
  set k := 1 + Cu B V2 ^ 2 * V2 / V1 with hk
  have k0 : 0 ≤ k := by positivity
  have dn := fun x y => (S.del_le x y).1
  have one : ∀ y, L1 m (fun x => S.rr x y) ≤ k * (1 + ∑ x, m x * del m u G0 G θ a β x y) := fun y => by
    set d := ∑ x, m x * del m u G0 G θ a β x y with hd
    have d0 : 0 ≤ d := sum_nonneg fun x _ => mul_nonneg (m0 x) (dn x y)
    have g1 : θ * u y ≤ Cu B V2 * 1 := by
      have : θ * u y = ug m u G0 y := by rw [← S.M.eig y]; unfold ug ap; exact sum_congr rfl fun z _ => by rw [S.L.s0 z y]; ring
      rw [this]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.up y) C0)
      unfold ug; rw [mul_sum]
      exact sum_le_sum fun x _ => by rw [S.L.s0 y x]; have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (S.M.bd x) (p0 x y)) (m0 x); linarith
    have g2 : ug m u (del m u G0 G θ a β) y ≤ Cu B V2 * d := by
      unfold ug; rw [hd, mul_sum]
      exact sum_le_sum fun x _ => by have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (S.M.bd x) (dn x y)) (m0 x); linarith
    have g3 : 0 ≤ ug m u (del m u G0 G θ a β) y := sum_nonneg fun x _ => mul_nonneg (m0 x) (mul_nonneg (S.M.u0 x) (dn x y))
    have g4 : 0 ≤ θ * u y := mul_nonneg S.θ0 (S.M.u0 y)
    have q : ∀ x, |S.rr x y| ≤ G0 x y + del m u G0 G θ a β x y + Cu B V2 * (Cu B V2 * (1 + d)) / V1 := fun x => by
      have a1 : |u x * (θ * u y - ug m u (del m u G0 G θ a β) y) / ∑ x, m x| ≤ Cu B V2 * (Cu B V2 * (1 + d)) / V1 := by
        rw [abs_div, abs_mul, abs_of_nonneg (S.M.u0 x), abs_of_pos V0]
        refine div_le_div₀ (by positivity) (mul_le_mul (S.M.bd x) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) C0) v0 S.L.vol1
      unfold rr
      have := abs_sub (G0 x y - del m u G0 G θ a β x y) (u x * (θ * u y - ug m u (del m u G0 G θ a β) y) / ∑ x, m x)
      have h2 := abs_sub (G0 x y) (del m u G0 G θ a β x y)
      rw [abs_of_nonneg (p0 x y), abs_of_nonneg (dn x y)] at h2
      linarith
    refine (L1_mono S.L.m0 q).trans ?_
    have e1 : ∑ x, m x * (G0 x y + del m u G0 G θ a β x y + Cu B V2 * (Cu B V2 * (1 + d)) / V1) = ∑ x, m x * G0 y x + d + Cu B V2 * (Cu B V2 * (1 + d)) / V1 * ∑ x, m x := by
      rw [hd, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [S.L.s0 y x]; ring
    rw [e1]
    have := S.up y
    have := mul_le_mul_of_nonneg_left S.L.vol2 (by positivity : 0 ≤ Cu B V2 * (Cu B V2 * (1 + d)) / V1)
    have : k * (1 + d) = 1 + d + Cu B V2 * (Cu B V2 * (1 + d)) / V1 * V2 := by rw [hk]; ring
    rw [this]; linarith
  have s1 := S.sums.1
  set q := lam * (X + (1 + tt m G)) ^ 2 with hq
  have q0 : 0 ≤ q := by positivity
  have q1 : lam * (X + (1 + tt m G)) * (1 + tt m G) ≤ q := by
    rw [hq, sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg l0 (by linarith))
  calc _ ≤ ∑ y, m y * (k * (1 + ∑ x, m x * del m u G0 G θ a β x y)) := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (one y) (m0 y)
    _ = k * (∑ y, m y + ∑ y, m y * ∑ x, m x * del m u G0 G θ a β x y) := by rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ k * (V2 + kd B V1 V2 * (V2 + V2 ^ 2) * q) := mul_le_mul_of_nonneg_left (add_le_add S.L.vol2 (s1.trans (mul_le_mul_of_nonneg_left q1 (by positivity)))) k0
    _ ≤ k * ((V2 + kd B V1 V2 * (V2 + V2 ^ 2)) * (1 + q)) := by
      refine mul_le_mul_of_nonneg_left ?_ k0
      have : 0 ≤ V2 * q := by positivity
      have : 0 ≤ kd B V1 V2 * (V2 + V2 ^ 2) := by positivity
      linarith
    _ = _ := by unfold kr; rw [← hk]; ring

/-- **`γ` is bounded in `L¹`.** -/
theorem gam1 (h : Sm B κ V1 V2 e a) : ∑ y, m y * L1 m (fun x => gam m u G x y) ≤ CI B κ V2 * (kr B V1 V2 * (1 + lam * (X + (1 + tt m G)) ^ 2)) := by
  have CI0 : 0 ≤ CI B κ V2 := by have := S.L.k0; have := S.L.Cu0; unfold CI; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left S.rr_le CI0)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have k := S.L.inv S.M (by linarith [S.e1]) S.D.a0 S.D.a3 le_rfl h (S.gam_orth y)
  simp only [S.gam_eq] at k
  have := mul_le_mul_of_nonneg_left k (S.m0 y)
  linarith

set_option maxHeartbeats 1600000 in
/-- **The trace of `γ`.** -/
theorem trace (h : Sm B κ V1 V2 e a) : |∑ x, m x * gam m u G x x - (∑ x, m x * G0 x x - θ) - a * (∑ x, m x * Propagator.cmp m G0 G0 x x - θ ^ 2)| ≤ kX B κ V1 V2 * (1 + lam * (X + (1 + tt m G)) ^ 2) := by
  have m0 := S.m0; have p0 := S.L.p0; have V0 := S.L.V0; have C0 := S.L.Cu0; have v0 := S.L.v0; have V20 := S.L.V20; have kd0 := S.kd0; have l0 := S.D.l0; have P1 := S.P1; have X0 := S.X0; have B0 := S.L.B0
  have a0 := S.D.a0; have a3 := S.D.a3; have t0 := S.θ0; have t1 := S.θ1
  set q := lam * (X + (1 + tt m G)) ^ 2 with hq
  have q0 : 0 ≤ q := by positivity
  have q1 : lam * (X + (1 + tt m G)) * (1 + tt m G) ≤ q := by
    rw [hq, sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg l0 (by linarith))
  obtain ⟨s1, s2, s3, s4⟩ := S.sums
  set δ := del m u G0 G θ a β with hδ
  have dn := fun x y => (S.del_le x y).1
  set W := uu m u δ / ∑ x, m x with hW
  have W0 : 0 ≤ W := div_nonneg S.uu_del.1 V0.le
  have W1 : W ≤ Cu B V2 ^ 2 / V1 * (kd B V1 V2 * (V2 + V2 ^ 2) * q) := by
    have h1 := S.uu_del.2.trans (mul_le_mul_of_nonneg_left (s1.trans (mul_le_mul_of_nonneg_left q1 (by positivity))) (sq_nonneg _))
    calc W ≤ Cu B V2 ^ 2 * (kd B V1 V2 * (V2 + V2 ^ 2) * q) / V1 := div_le_div₀ (by positivity) h1 v0 S.L.vol1
      _ = _ := by ring
  -- `tr(F r)` for `F = 1, G₀, G₀²`
  have gen : ∀ (F : ι → ι → ℝ) (t : ℝ), (∀ x, ∑ z, m z * (F x z * u z) = t * u x) → ∑ x, m x * ∑ z, m z * (F x z * S.rr z x) = ∑ x, m x * Propagator.cmp m F G0 x x - ∑ x, m x * ∑ z, m z * (F x z * δ z x) - t * (θ - W) := fun F t hF => by
    have e1 : ∀ x, ∑ z, m z * (F x z * S.rr z x) = Propagator.cmp m F G0 x x - ∑ z, m z * (F x z * δ z x) - t * (θ * u x ^ 2 - u x * ug m u δ x) / ∑ x, m x := fun x => by
      have : ∑ z, m z * (F x z * S.rr z x) = Propagator.cmp m F G0 x x - ∑ z, m z * (F x z * δ z x) - (∑ z, m z * (F x z * u z)) * ((θ * u x - ug m u δ x) / ∑ x, m x) := by
        rw [sum_mul]; nth_rewrite 1 [Propagator.cmp]; rw [← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun z _ => by unfold rr; ring
      rw [this, hF]; ring
    have sp : ∀ a b c : ι → ℝ, ∑ x, m x * (a x - b x - c x) = ∑ x, m x * a x - ∑ x, m x * b x - ∑ x, m x * c x := fun a b c => by
      rw [← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    have : ∑ x, m x * (t * (θ * u x ^ 2 - u x * ug m u δ x) / ∑ x, m x) = t * (θ * (∑ x, m x * u x ^ 2) - uu m u δ) / ∑ x, m x := by
      unfold uu; rw [mul_sum, ← sum_sub_distrib, mul_sum, sum_div]; exact sum_congr rfl fun _ _ => by ring
    simp only [e1]
    rw [sp, this, S.M.nrm, hW]; field_simp
  have ev : ∀ x, ∑ z, m z * (G0 x z * u z) = θ * u x := S.M.eig
  have ev2 : ∀ x, ∑ z, m z * (Propagator.cmp m G0 G0 x z * u z) = θ ^ 2 * u x := fun x => by
    have h1 := ap_ap (m := m) (G := G0) G0 u x
    have h2 : ap m G0 u = fun z => θ * u z := funext S.M.eig
    rw [h2, ap_smul, S.M.eig] at h1
    change ap m (Propagator.cmp m G0 G0) u x = _
    rw [← h1]; ring
  have r1 := gen G0 θ ev
  have r2 := gen (Propagator.cmp m G0 G0) (θ ^ 2) ev2
  have r0 : ∑ x, m x * S.rr x x = ∑ x, m x * G0 x x - ∑ x, m x * δ x x - (θ - W) := by
    have : ∑ x, m x * S.rr x x = ∑ x, m x * G0 x x - ∑ x, m x * δ x x - (θ * (∑ x, m x * u x ^ 2) - uu m u δ) / ∑ x, m x := by
      have k : (θ * (∑ x, m x * u x ^ 2) - uu m u δ) / ∑ x, m x = ∑ x, (θ * (m x * u x ^ 2) - m x * (u x * ug m u δ x)) / ∑ x, m x := by
        unfold uu; rw [mul_sum, ← sum_sub_distrib, sum_div]
      rw [k, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by unfold rr; ring
    rw [this, S.M.nrm, hW]; field_simp
  -- three insertions
  have ge : ∀ x y, gam m u G x y = S.rr x y + a * ap m G0 (fun z => gam m u G z y) x := fun x y => by rw [← S.gam_eq x y]; ring
  have ins : ∀ F : ι → ι → ℝ, ∑ x, m x * ∑ z, m z * (F x z * gam m u G z x) = ∑ x, m x * ∑ z, m z * (F x z * S.rr z x) + a * ∑ x, m x * ∑ z, m z * (Propagator.cmp m F G0 x z * gam m u G z x) := fun F => by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h1 := ap_ap (m := m) (G := G0) F (fun z => gam m u G z x) x
    unfold ap at h1
    have h2 : ∑ z, m z * (F x z * gam m u G z x) = ∑ z, m z * (F x z * S.rr z x) + a * ∑ z, m z * (F x z * ∑ z_1, m z_1 * (G0 z z_1 * gam m u G z_1 x)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      nth_rewrite 1 [ge z x]; unfold ap; ring
    rw [h2, h1]; ring
  have i0 : ∑ x, m x * gam m u G x x = ∑ x, m x * S.rr x x + a * ∑ x, m x * ∑ z, m z * (G0 x z * gam m u G z x) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by nth_rewrite 1 [ge x x]; unfold ap; ring
  have i1 := ins G0
  have i2 := ins (Propagator.cmp m G0 G0)
  set R := ∑ x, m x * ∑ z, m z * (Propagator.cmp m (Propagator.cmp m G0 G0) G0 x z * gam m u G z x) with hR
  have R1 : |R| ≤ B * (CI B κ V2 * (kr B V1 V2 * (1 + q))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.gam1 h) B0)
    rw [hR]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (m0 x)]
    have : |∑ z, m z * (Propagator.cmp m (Propagator.cmp m G0 G0) G0 x z * gam m u G z x)| ≤ B * L1 m fun z => gam m u G z x := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      unfold L1; rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      have t := S.L.three x z; have t' := S.c3 x z
      rw [Propagator.cmp_assoc] at t t'
      rw [abs_mul, abs_mul, abs_of_nonneg (m0 z), abs_of_nonneg t']
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (abs_nonneg (gam m u G z x))) (m0 z)
      linarith
    have := mul_le_mul_of_nonneg_left this (m0 x)
    linarith
  set t3 := ∑ x, m x * Propagator.cmp m (Propagator.cmp m G0 G0) G0 x x with ht3
  have t30 : 0 ≤ t3 ∧ t3 ≤ B * V2 := by
    refine ⟨sum_nonneg fun x _ => mul_nonneg (m0 x) (by rw [← Propagator.cmp_assoc]; exact S.c3 x x), ?_⟩
    calc t3 ≤ ∑ x, m x * B := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by rw [← Propagator.cmp_assoc]; exact S.L.three x x) (m0 x)
      _ = B * ∑ x, m x := by rw [← sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left S.L.vol2 B0
  set d0 := ∑ x, m x * δ x x
  set d1 := ∑ x, m x * ∑ z, m z * (G0 x z * δ z x)
  set d2 := ∑ x, m x * ∑ z, m z * (Propagator.cmp m G0 G0 x z * δ z x)
  have n0 : 0 ≤ d0 := sum_nonneg fun x _ => mul_nonneg (m0 x) (dn x x)
  have n1 : 0 ≤ d1 := sum_nonneg fun x _ => mul_nonneg (m0 x) (sum_nonneg fun z _ => mul_nonneg (m0 z) (mul_nonneg (p0 x z) (dn z x)))
  have n2 : 0 ≤ d2 := sum_nonneg fun x _ => mul_nonneg (m0 x) (sum_nonneg fun z _ => mul_nonneg (m0 z) (mul_nonneg (S.c2 x z) (dn z x)))
  have key : ∑ x, m x * gam m u G x x - (∑ x, m x * G0 x x - θ) - a * (∑ x, m x * Propagator.cmp m G0 G0 x x - θ ^ 2)
      = a ^ 2 * (t3 - θ ^ 3) + W * (1 + a * θ + a ^ 2 * θ ^ 2) - (d0 + a * d1 + a ^ 2 * d2) + a ^ 3 * R := by
    rw [i0, i1, i2, r0, r1, r2]; ring
  rw [key]
  have aa : a ^ 2 ≤ 9 := by nlinarith
  have aaa : a ^ 3 ≤ 27 := by nlinarith [mul_nonneg a0 a0]
  have a2 : 0 ≤ a ^ 2 := sq_nonneg a
  have a33 : 0 ≤ a ^ 3 := by positivity
  have th3 : 0 ≤ θ ^ 3 ∧ θ ^ 3 ≤ 1 := ⟨by positivity, pow_le_one₀ t0 t1⟩
  have th2 : 0 ≤ θ ^ 2 ∧ θ ^ 2 ≤ 1 := ⟨by positivity, pow_le_one₀ t0 t1⟩
  have b1 : |a ^ 2 * (t3 - θ ^ 3)| ≤ 9 * (B * V2 + 1) := by
    rw [abs_mul, abs_of_nonneg a2]
    refine mul_le_mul aa (abs_le.2 ⟨by nlinarith [mul_nonneg B0 V20.le], by linarith⟩) (abs_nonneg _) (by norm_num)
  have b2 : |W * (1 + a * θ + a ^ 2 * θ ^ 2)| ≤ 13 * (Cu B V2 ^ 2 / V1 * (kd B V1 V2 * (V2 + V2 ^ 2) * q)) := by
    have h1 : a * θ ≤ 3 := by nlinarith
    have h2 : a ^ 2 * θ ^ 2 ≤ 9 := by nlinarith
    have h3 : 0 ≤ a * θ := by positivity
    have h4 : 0 ≤ a ^ 2 * θ ^ 2 := by positivity
    rw [abs_of_nonneg (mul_nonneg W0 (by linarith))]
    calc _ ≤ W * 13 := mul_le_mul_of_nonneg_left (by linarith) W0
      _ ≤ _ := by linarith
  have b3 : |d0 + a * d1 + a ^ 2 * d2| ≤ kd B V1 V2 * V2 * q + 3 * (kd B V1 V2 * ((B + 1) * V2) * q) + 9 * (kd B V1 V2 * ((B + 1) * V2) * q) := by
    have h1 : a * d1 ≤ 3 * (kd B V1 V2 * ((B + 1) * V2) * q) := mul_le_mul a3 s3 n1 (by norm_num)
    have h2 : a ^ 2 * d2 ≤ 9 * (kd B V1 V2 * ((B + 1) * V2) * q) := mul_le_mul aa s4 n2 (by norm_num)
    rw [abs_of_nonneg (by positivity)]
    linarith
  have b4 : |a ^ 3 * R| ≤ 27 * (B * (CI B κ V2 * (kr B V1 V2 * (1 + q)))) := by
    rw [abs_mul, abs_of_nonneg a33]; exact mul_le_mul aaa R1 (abs_nonneg _) (by norm_num)
  have tri : ∀ p q r s : ℝ, |p + q - r + s| ≤ |p| + |q| + |r| + |s| := fun p q r s => by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  refine (tri _ _ _ _).trans ((add_le_add (add_le_add (add_le_add b1 b2) b3) b4).trans ?_)
  have n1 : 0 ≤ 9 * (B * V2 + 1) * q := by positivity
  have n2 : 0 ≤ kd B V1 V2 * (V2 + 3 * (B + 1) * V2 + 9 * (B + 1) * V2 + 13 * Cu B V2 ^ 2 / V1 * (V2 + V2 ^ 2)) := by positivity
  have k : kX B κ V1 V2 * (1 + q) = 9 * (B * V2 + 1) + 13 * (Cu B V2 ^ 2 / V1 * (kd B V1 V2 * (V2 + V2 ^ 2) * q)) + (kd B V1 V2 * V2 * q + 3 * (kd B V1 V2 * ((B + 1) * V2) * q) + 9 * (kd B V1 V2 * ((B + 1) * V2) * q)) + 27 * (B * (CI B κ V2 * (kr B V1 V2 * (1 + q))))
      + 9 * (B * V2 + 1) * q + kd B V1 V2 * (V2 + 3 * (B + 1) * V2 + 9 * (B + 1) * V2 + 13 * Cu B V2 ^ 2 / V1 * (V2 + V2 ^ 2)) := by unfold kX; ring
  rw [k]; linarith

end Sys
end DSTriviality.Light1
