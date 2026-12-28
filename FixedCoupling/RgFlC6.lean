import FixedCoupling.RgFlC4
/-!
# Packages F3, F4, part 6: the weights, the form of the background, and room in the domain
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
variable {E : fl_Par} {j : ℕ} {g B : ℝ}

/-! ### The pointwise bound -/
theorem flC_P.mono {V : E.Pot} {x a a'} (h : flC_P E j V x a) (h' : a ≤ a') : flC_P E j V x a' := fun S hS => (h S hS).trans h'
theorem flC_P.add {V V' : E.Pot} {x a a'} (h : flC_P E j V x a) (h' : flC_P E j V' x a') : flC_P E j (V + V') x (a + a') := fun S hS => by
  have w0 := stD_w_nonneg E.L j (E.ℓ j).2 S
  refine (mul_le_mul_of_nonneg_left (norm_add_le (V x S) (V' x S)) w0).trans ?_
  rw [mul_add]; exact add_le_add (h S hS) (h' S hS)
theorem flC_P.smul {V : E.Pot} {x a} (h : flC_P E j V x a) (c : ℂ) : flC_P E j (c • V) x (‖c‖ * a) := fun S hS => by
  show _ * ‖c * V x S‖ ≤ _
  rw [norm_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left (h S hS) (norm_nonneg _)
theorem flC_P.sub {V V' : E.Pot} {x a a'} (h : flC_P E j V x a) (h' : flC_P E j V' x a') : flC_P E j (V - V') x (a + a') := by
  have := h.add (h'.smul (-1)); simpa [sub_eq_add_neg] using this
theorem flC_P.congr {V V' : E.Pot} {x a} (h : flC_P E j V x a) (e : V' x = V x) : flC_P E j V' x a := fun S hS => by rw [e]; exact h S hS
theorem flC_P.nV {V : E.Pot} {a} (ha : 0 ≤ a) (h1 : ∀ x, V x one = 0) (h : ∀ x, flC_P E j V x a) : st_nV j (E.ℓ j) V ≤ a :=
  stD_nV_le (E.ℓ j).2 ha fun x S => by
    by_cases hS : S = one
    · subst hS; simp [h1, ha]
    · exact h x S hS
theorem flC_P_of {V : E.Pot} {a} (h : st_nV j (E.ℓ j) V ≤ a) (x) : flC_P E j V x a := fun S _ => (stD_coef j (E.ℓ j).2 V x S).trans h
/-- A bound on a set of blocks. -/
def flC_Bd (E : fl_Par) (j : ℕ) (W : Finset (E.Blk j)) (V : E.Pot) (a : ℝ) : Prop := ∀ x, st_bk j x ∈ W → flC_P E j V x a
theorem flC_Bd.nV {W : Finset (E.Blk j)} {V : E.Pot} {a} (h : flC_Bd E j W V a) (ha : 0 ≤ a) (h1 : ∀ x, V x one = 0) : st_nV j (E.ℓ j) (flC_tV W V) ≤ a := by
  refine flC_P.nV ha (fun x => ?_) fun x => ?_ <;> by_cases hx : st_bk j x ∈ W
  · rw [flC_tV_in V hx]; exact h1 x
  · rw [flC_tV_out V hx]; rfl
  · exact (h x hx).congr (flC_tV_in V hx)
  · intro S _; rw [flC_tV_out V hx]; simp [ha]

/-! ### The weights -/
theorem flC_S.L0 (h : flC_S E j) : (81 : ℝ) ≤ E.L := by exact_mod_cast h.sc.hL
theorem flC_S.l1 (h : flC_S E j) : (1 : ℝ) ≤ E.q.l₀ := (one_le_pow₀ (by have := h.L0; linarith)).trans h.Q.l0
theorem flC_w (L : ℕ) [NeZero L] (l₀ : ℝ≥0) (j : ℕ) : st_w L j (mom_l l₀ L j) four = 4 * (l₀ : ℝ) ^ 4 ∧
    st_w L j (mom_l l₀ L j) two = 2 * (l₀ : ℝ) ^ 2 * (L : ℝ) ^ (2 * j) ∧ (∀ μ, st_w L j (mom_l l₀ L j) (d1 μ) = (l₀ : ℝ) ^ 2 * (L : ℝ) ^ j) ∧
    (∀ p, st_w L j (mom_l l₀ L j) (dd p) = (l₀ : ℝ) ^ 2) ∧ ∀ p, st_w L j (mom_l l₀ L j) (gg p) = (l₀ : ℝ) ^ 2 := by
  have L0 : ((L : ℝ) ^ j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
  have e : ((mom_l l₀ L j : ℝ≥0) : ℝ) = l₀ / (L : ℝ) ^ j := by unfold mom_l; push_cast; rfl
  have e4 : (L : ℝ) ^ (4 * j) = ((L : ℝ) ^ j) ^ 4 := by rw [← pow_mul, mul_comm]
  have e2 : (L : ℝ) ^ (2 * j) = ((L : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
  refine ⟨?_, ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩ <;> simp only [st_w, st_fac, sY_deg, sY_dif, e, e4, e2] <;> field_simp

/-- The change of scale: at most `L²`, at most `L` away from `φ²`. -/
theorem flC_wup (h : flC_S E j) (S) (hS : S ≠ one) : st_w E.L (j + 1) (E.ℓ (j + 1)) S ≤ (E.L : ℝ) ^ 2 * st_w E.L j (E.ℓ j) S ∧
    (S ≠ two → st_w E.L (j + 1) (E.ℓ (j + 1)) S ≤ E.L * st_w E.L j (E.ℓ j) S) := by
  have L1 : (1 : ℝ) ≤ E.L := by have := h.L0; linarith
  have L2 : (E.L : ℝ) ≤ (E.L : ℝ) ^ 2 := by nlinarith
  have L3 : (1 : ℝ) ≤ (E.L : ℝ) ^ 2 := by nlinarith
  have l0 : (0 : ℝ) ≤ E.q.l₀ := E.q.l₀.2
  obtain ⟨a1, a2, a3, a4, a5⟩ := flC_w E.L E.q.l₀ j
  obtain ⟨b1, b2, b3, b4, b5⟩ := flC_w E.L E.q.l₀ (j + 1)
  unfold fl_Par.ℓ
  cases S with
  | one => exact absurd rfl hS
  | two => rw [a2, b2]; exact ⟨le_of_eq (by ring), fun h => absurd rfl h⟩
  | four => rw [a1, b1]; have : 0 ≤ 4 * (E.q.l₀ : ℝ) ^ 4 := by positivity
            exact ⟨le_mul_of_one_le_left this L3, fun _ => le_mul_of_one_le_left this L1⟩
  | d1 μ => rw [a3, b3]; have : 0 ≤ (E.q.l₀ : ℝ) ^ 2 * (E.L : ℝ) ^ j := by positivity
            refine ⟨?_, fun _ => le_of_eq (by ring)⟩
            calc _ = (E.L : ℝ) * ((E.q.l₀ : ℝ) ^ 2 * (E.L : ℝ) ^ j) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right L2 this
  | dd p => rw [a4, b4]; have : 0 ≤ (E.q.l₀ : ℝ) ^ 2 := by positivity
            exact ⟨le_mul_of_one_le_left this L3, fun _ => le_mul_of_one_le_left this L1⟩
  | gg p => rw [a5, b5]; have : 0 ≤ (E.q.l₀ : ℝ) ^ 2 := by positivity
            exact ⟨le_mul_of_one_le_left this L3, fun _ => le_mul_of_one_le_left this L1⟩

/-! ### The background -/
theorem flC_bgF (hj : j ≤ E.N) {r Cp : ℝ} {q : st_Prm} {w Γ : st_Cov E.L E.N} {V : E.Pot} {K : E.Act j} {γ : ℂ} (hb : st_Bg q g Cp r w Γ V K γ) (x : E.Site) :
    (∀ μ, V x (d1 μ) = 0) ∧ (∀ p, V x (gg p) = 0) ∧ ∀ p, V x (dd p) = 0 ∨ V x (dd p) = V 0 (dd ⟨(0, 0), le_rfl⟩) := by
  have gU : ∀ T, st_pres E.L E.N j T → ∀ S, V 0 (T.lab S) = T.sg S * V 0 S := fun T hT S => by
    have := hb.symV T hT 0 S; rwa [hb.const _ 0] at this
  have hrf : ∀ μ, st_pres E.L E.N j (stF_rf ((E.L : ℤ) ^ j) μ) := fun μ => stF_good hj fun i => by
    by_cases h : i = μ
    · exact Or.inr ⟨by simp [stF_rf, h], 1, by simp [stF_rf, h]⟩
    · exact Or.inl ⟨by simp [stF_rf, h], 0, by simp [stF_rf, h]⟩
  have hsw : ∀ μ, st_pres E.L E.N j (stF_sw μ) := fun μ => stF_good hj fun i => Or.inl ⟨rfl, 0, by simp [stF_sw]⟩
  have neg : ∀ {z : ℂ}, z = ((-1 : ℝ) : ℂ) * z → z = 0 := fun {z} h => by push_cast at h; linear_combination (1 / 2 : ℂ) * h
  rw [hb.const x 0]
  refine ⟨fun μ => ?_, fun p => hb.no_gv 0 p, fun p => ?_⟩
  · refine neg ?_
    have := gU _ (hrf μ) (d1 μ)
    rw [stF_lab_id rfl] at this
    rwa [show (stF_rf ((E.L : ℤ) ^ j) μ).sg (d1 μ) = -1 by simp [sY_Sym.sg, sY_Sym.s, stF_rf]] at this
  · by_cases hp : p.1.1 = p.1.2
    · right
      have hl : sY_sP ((stF_sw p.1.1).σ 0) ((stF_sw p.1.1).σ 0) = p := by
        simp only [stF_sw, Equiv.swap_apply_left]
        conv_lhs => rw [show sY_sP p.1.1 p.1.1 = sY_sP p.1.1 p.1.2 by rw [← hp]]
        exact sY_sP_self p
      have := gU _ (hsw p.1.1) (dd ⟨(0, 0), le_rfl⟩)
      simp only [sY_Sym.lab, hl] at this
      rw [this]; simp [sY_Sym.sg, sY_Sym.s, stF_sw]
    · left
      refine neg ?_
      have := gU _ (hrf p.1.1) (dd p)
      rw [stF_lab_id rfl] at this
      rwa [show (stF_rf ((E.L : ℤ) ^ j) p.1.1).sg (dd p) = -1 by simp [sY_Sym.sg, sY_Sym.s, stF_rf, Ne.symm hp]] at this

/-- **Room**: `Vb + V'` lies in `𝒟_B`. -/
theorem flC_room (h : flC_S E j) (hg : 0 < g) {r : ℝ} {w Γ : st_Cov E.L E.N} {Vb : E.Pot} {Kb : E.Act j} {γ : ℂ}
    (hb : st_Bg E.q g E.Cp r w Γ Vb Kb γ) (h4 : |(4 * Vb 0 four).re - g| ≤ g / 2) (hz : ‖Vb 0 (dd ⟨(0, 0), le_rfl⟩)‖ ≤ E.Cp / 2 * g)
    {V' : E.Pot} (hr : ∀ x S, (V' x S).im = 0) (h1 : ∀ x, V' x one = 0) (h2 : ∀ x, ‖2 * V' x two‖ ≤ (B - 1) * E.Cp * g / (E.L : ℝ) ^ (2 * j))
    (h3 : ∀ x S, S ≠ one → S ≠ two → st_w E.L j (E.ℓ j) S * ‖V' x S‖ ≤ g / 4) : st_DB j g B E.Cp (Vb + V') := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := flC_w E.L E.q.l₀ j
  have l1 := h.l1
  have L1 : (0 : ℝ) < E.L := by have := h.L0; linarith
  have Lj : 0 < (E.L : ℝ) ^ j := by positivity
  have hC := h.Q.Cp1
  have e2 : (E.L : ℝ) ^ (2 * j) = ((E.L : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
  have l2 : (1 : ℝ) ≤ (E.q.l₀ : ℝ) ^ 2 := one_le_pow₀ l1
  have l4 : (1 : ℝ) ≤ (E.q.l₀ : ℝ) ^ 4 := one_le_pow₀ l1
  have f4 : ∀ x, |(4 * V' x four).re| ≤ g / 4 := fun x => by
    have := h3 x four (by decide) (by decide)
    unfold fl_Par.ℓ at this; rw [a1] at this
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]; simp only [Complex.norm_ofNat]
    nlinarith [norm_nonneg (V' x four)]
  have hd := hb.dom
  refine ⟨fun x S => by simp [hd.real, hr], fun x => by simp [hd.u, h1], fun x => ?_, fun x => ?_, fun x => ?_, fun x S s1 s2 s4 => ?_⟩
  · have := abs_le.1 (f4 x); have := abs_le.1 h4
    have e : (4 * (Vb + V') x four).re = (4 * Vb 0 four).re + (4 * V' x four).re := by rw [Pi.add_apply, Pi.add_apply, hb.const x 0]; simp [mul_add]
    rw [e]; linarith
  · have := abs_le.1 (f4 x); have := abs_le.1 h4
    have e : (4 * (Vb + V') x four).re = (4 * Vb 0 four).re + (4 * V' x four).re := by rw [Pi.add_apply, Pi.add_apply, hb.const x 0]; simp [mul_add]
    rw [e]; linarith
  · have e : 2 * (Vb + V') x two = 2 * Vb x two + 2 * V' x two := by simp [mul_add]
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (hd.ν x) (h2 x)).trans (le_of_eq ?_))
    ring
  · obtain ⟨b1, b2, b3⟩ := flC_bgF (by have := h.hj; omega) hb x
    have hC' : 0 ≤ E.Cp * g := by positivity
    have w3 := h3 x S s1 s2
    unfold fl_Par.ℓ at w3
    rw [Pi.add_apply, Pi.add_apply]
    cases S with
    | one => exact absurd rfl s1
    | two => exact absurd rfl s2
    | four => exact absurd rfl s4
    | d1 μ =>
      rw [b1 μ, zero_add]
      rw [a3] at w3
      simp only [sY_dif, e2]
      rw [show E.Cp * g * ((E.L : ℝ) ^ j) ^ ((1 : ℕ) : ℤ) / ((E.L : ℝ) ^ j) ^ 2 = E.Cp * g / (E.L : ℝ) ^ j by rw [Nat.cast_one, zpow_one]; field_simp, le_div_iff₀ Lj]
      have : ‖V' x (d1 μ)‖ * (E.L : ℝ) ^ j ≤ (E.q.l₀ : ℝ) ^ 2 * (E.L : ℝ) ^ j * ‖V' x (d1 μ)‖ := by
        have : 0 ≤ (E.L : ℝ) ^ j * ‖V' x (d1 μ)‖ := by positivity
        nlinarith
      nlinarith
    | dd p =>
      rw [a4] at w3
      simp only [sY_dif, e2]
      rw [show E.Cp * g * ((E.L : ℝ) ^ j) ^ ((2 : ℕ) : ℤ) / ((E.L : ℝ) ^ j) ^ 2 = E.Cp * g by rw [zpow_natCast]; field_simp]
      have h5 : ‖Vb x (dd p)‖ ≤ E.Cp / 2 * g := by
        rcases b3 p with e | e <;> rw [e]
        · rw [norm_zero]; positivity
        · exact hz
      have h6 : ‖V' x (dd p)‖ ≤ g / 4 := by nlinarith [norm_nonneg (V' x (dd p))]
      refine (norm_add_le _ _).trans ?_
      nlinarith
    | gg p =>
      rw [a5] at w3
      simp only [sY_dif, e2, b2 p, zero_add]
      rw [show E.Cp * g * ((E.L : ℝ) ^ j) ^ ((2 : ℕ) : ℤ) / ((E.L : ℝ) ^ j) ^ 2 = E.Cp * g by rw [zpow_natCast]; field_simp]
      have h6 : ‖V' x (gg p)‖ ≤ g / 4 := by nlinarith [norm_nonneg (V' x (gg p))]
      nlinarith
end Rg
