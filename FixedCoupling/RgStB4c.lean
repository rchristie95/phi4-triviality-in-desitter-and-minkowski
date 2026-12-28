import FixedCoupling.RgStB4b
/-!
# Package 2, part 4c: Spec2d
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

/-- The bound of `W` at the lower scale, with constant `K`. -/
def stB_Lo (E : st_Env) (K : ℝ) : Prop := ∀ (s : Bool) (A A' : E.Pot) x,
    ∑ y, E.T' s (st_oml x (st_FC E.w (st_Vx A x) (st_Vx A' y))) 0 ≤ ENNReal.ofReal (K * (E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A * E.nv s A'))
/-- The bound of `W` at the upper scale, with constant `K`. -/
def stB_Up (E : st_Env) (K : ℝ) : Prop := ∀ (s : Bool) (A A' : E.Pot) x,
    ∑ y, E.Tp s (st_oml x (st_FC (E.w + E.Γ) (st_Vx A x) (st_Vx A' y))) 0 ≤ ENNReal.ofReal (K * (E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nvp s A * E.nvp s A'))

/-- The potential with `E₊θA₀ = A`. -/
noncomputable def stB_A0 (E : st_Env) (A : E.Pot) : E.Pot := fun x => st_locx x (st_heat (-(1 / 2)) E.Γ (st_Vx A x))
theorem stB_A0_eq (h1a : Spec1a) (h1b : Spec1b) (h1d : Spec1d) (h1e : Spec1e) (h1f : Spec1f) {E : st_Env} (hE : E.Ok) (A : E.Pot) : st_EV E.Γ (stB_A0 E A) = A := by
  obtain ⟨hΓ, -, iΓ, -⟩ := st_2a E hE
  funext x
  have p := (h1a E hE A x).1
  have e0 : ∀ B B' : E.Pot, B x = B' x → st_Vx B x = st_Vx B' x := fun B B' h => by funext φ; simp only [st_Vx, h]
  have e1 : st_Vx (stB_A0 E A) x = st_heat (-(1 / 2)) E.Γ (st_Vx A x) :=
    (e0 _ (fun _ => st_locx x (st_heat (-(1 / 2)) E.Γ (st_Vx A x))) rfl).trans ((h1f E hE E.Γ hΓ iΓ A x).1 (-(1 / 2)))
  have e2 : st_E E.Γ (st_Vx (stB_A0 E A) x) = st_Vx A x := by
    have q : mom_pol 20 (st_heat (-(1 / 2)) E.Γ (st_Vx A x)) := stA_pol_mono (by norm_num) (stB_heat_pol hE hΓ _ p)
    rw [e1, (h1d E hE E.Γ hΓ).1 _ q]
    exact (h1b E hE E.Γ E.Γ hΓ hΓ (1 / 2) _ (stA_pol_mono (by norm_num) p)).2.2.1
  exact (congrArg (st_locx x) e2).trans ((h1e E hE x).1 A)

theorem stB_step (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h1e : Spec1e) (h1f : Spec1f) (h1h : Spec1h) (h2c : Spec2c) (h2i : Spec2i) (h3f : Spec3f)
    (h3j : Spec3j) : st_lvl1 fun E C => ∀ K : ℝ, 0 ≤ K → stB_Lo E K → stB_Up E (K / (2 * (E.L : ℝ) ^ 4) + C) := by
  refine st_lvl1_imp ?_ (st_lvl1_and (st_lvl01 (st_lvl0_and (stB_term1 h1b h3f) h2i)) (stB_term2 h1a h1b h1d h2c h3j))
  rintro E hE C hC ⟨⟨C₁, l1, c1, ⟨-, -, -, h1⟩, C₂, l2, c2, h2⟩, C₃, l3, c3, h3⟩ K hK hLo s A A' x
  obtain ⟨hΓ, hw, iΓ, iw, RΓ, Rw, -⟩ := st_2a E hE
  have hN := stB_hjN hE
  let A₀ := stB_A0 E A
  let A₀' := stB_A0 E A'
  have eA : st_EV E.Γ A₀ = A := stB_A0_eq h1a h1b h1d h1e h1f hE A
  have eA' : st_EV E.Γ A₀' = A' := stB_A0_eq h1a h1b h1d h1e h1f hE A'
  have nA : E.nv s A₀ ≤ 2 * E.nv s A := (h2 s _ (Or.inr rfl)).1 A
  have nA' : E.nv s A₀' ≤ 2 * E.nv s A' := (h2 s _ (Or.inr rfl)).1 A'
  let G : E.Site → E.Fn := fun y => st_oml x (st_FC E.w (st_Vx A₀ x) (st_Vx A₀' y))
  have pG : ∀ y, mom_pol 9 (G y) := fun y => stA_pol_mono (by norm_num)
    (stB_oml_pol h1a hE (k := 7) (by norm_num) (stB_FC_pol hw (h1a E hE A₀ x).1 (h1a E hE A₀' y).1) x)
  have rG : ∀ y, st_Reg (G y) (st_nb 15 (st_bk E.j x : E.Bk)) := fun y => by
    have := stB_FC1_nb h1a h1b h1d hE hw (i := E.j) (by omega) Rw A₀ A₀' x y
    exact stB_oml_reg h1a hE this.1 x this.2
  have key : ∀ y, st_oml x (st_FC (E.w + E.Γ) (st_Vx A x) (st_Vx A' y)) =
      st_oml x (st_heat (1 / 2) E.Γ (G y)) + st_oml x (st_FC E.Γ (st_Vx A x) (st_Vx A' y)) := fun y => by
    have := h1h E hE E.w E.Γ hw hΓ iw iΓ A₀ A₀' x {y}
    rw [eA, eA'] at this
    simp only [st_VX, sum_singleton] at this
    rw [this, (h1d E hE E.Γ hΓ).1 _ (stA_pol_mono (by norm_num) (pG y))]
    exact stB_oml_add h1e hE x (stB_heat_pol hE hΓ _ (pG y)).1 (stB_FC_pol hΓ (h1a E hE A x).1 (h1a E hE A' y).1).1
  have b1 : ∑ y, E.Tp s (st_oml x (st_heat (1 / 2) E.Γ (G y))) 0 ≤
      ENNReal.ofReal (K / (2 * (E.L : ℝ) ^ 4) * (E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nvp s A * E.nvp s A')) := by
    refine (sum_le_sum fun y _ => h1 s x (G y) (pG y) (rG y)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_right (hLo s A₀ A₀' x) _).trans ?_
    have := stB_nV_nonneg E.j (E.H s) A₀
    have := stB_nV_nonneg E.j (E.H s) A₀'
    have := stB_nV_nonneg (E.j + 1) (E.Hp s) A
    have := stB_nV_nonneg (E.j + 1) (E.Hp s) A'
    have := stB_Lpos hE
    have := stB_ra_pos hE s
    have m1 := (stB_nvp hE s A).2
    have m2 := (stB_nvp hE s A').2
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ 1 / (2048 * (E.L : ℝ) ^ 4) * (K * (E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * (32 * E.nvp s A) * (32 * E.nvp s A'))) := by
          gcongr
          · linarith
          · linarith
      _ = _ := by field_simp; ring
  have sm1 : ∀ y, ContDiff ℝ ∞ (st_oml x (st_heat (1 / 2) E.Γ (G y))) := fun y =>
    (stB_oml_pol h1a hE (k := 9) (by norm_num) (stB_heat_pol hE hΓ _ (pG y)) x).1
  have sm2 : ∀ y, ContDiff ℝ ∞ (st_oml x (st_FC E.Γ (st_Vx A x) (st_Vx A' y))) := fun y =>
    (stB_oml_pol h1a hE (k := 7) (by norm_num) (stB_FC_pol hΓ (h1a E hE A x).1 (h1a E hE A' y).1) x).1
  simp only [key]
  refine (sum_le_sum fun y _ => norm_T_add_le _ (sm1 y) (sm2 y) 0).trans ?_
  rw [sum_add_distrib]
  have n1 := stB_nV_nonneg (E.j + 1) (E.Hp s) A
  have n2 := stB_nV_nonneg (E.j + 1) (E.Hp s) A'
  have := stB_Lpos hE
  have := stB_ra_pos hE s
  refine (add_le_add b1 (h3 s A A' x)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by have : 0 ≤ C₃ := by linarith
                                               positivity), ← add_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith

theorem stB_ra_at {E : st_Env} (hE : E.Ok) {i : ℕ} (hi : i ≤ E.j) (s : Bool) : (stB_at E i).ra s = E.ra s := by
  have h := stB_at_ok hE hi
  cases s
  · rw [stB_ra_false h, stB_ra_false hE]
  · rw [stB_ra_true h, stB_ra_true hE]; rfl
theorem stB_FC_zero0 (h1b : Spec1b) (h1d : Spec1d) {E : st_Env} (hE : E.Ok) {A A' : E.Fn} (hA : mom_pol 5 A) (hA' : mom_pol 5 A') :
    st_FC (0 : st_Cov E.L E.N) A A' = 0 :=
  stB_FC_zero h1b h1d hE Matrix.PosSemidef.zero hA hA' (Y := Set.univ) (Y' := Set.univ) (fun φ ψ e => by rw [funext fun x => e x trivial])
    (fun φ ψ e => by rw [funext fun x => e x trivial]) fun _ _ _ _ => rfl

theorem st_2d (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (h1e : Spec1e) (h1f : Spec1f) (h1h : Spec1h) (h2c : Spec2c) (h2i : Spec2i) (h3f : Spec3f)
    (h3j : Spec3j) : Spec2d := by
  refine st_lvl1_mono (fun _ _ _ _ L _ _ _ C => 2 * (1 + (L : ℝ) ^ 4) * C) (fun _ _ _ _ L _ _ _ C h => ?_) ?_
    (stB_lvl1_at (stB_step h1a h1b h1c h1d h1e h1f h1h h2c h2i h3f h3j))
  · have : (0:ℝ) ≤ (L:ℝ) ^ 4 := by positivity
    nlinarith
  rintro E hE C hC ⟨h, hi⟩
  have L0 := stB_Lpos hE
  have C0 : 0 ≤ C := by linarith
  let K := 2 * (E.L : ℝ) ^ 4 * C
  have K0 : 0 ≤ K := by positivity
  have eK : K / (2 * (E.L : ℝ) ^ 4) + C = 2 * C := by simp only [K]; field_simp; ring
  have ind : ∀ i ≤ E.j, stB_Lo (stB_at E i) K := by
    intro i
    induction i with
    | zero =>
      intro hi s A A' x
      have ok := stB_at_ok hE hi
      have w0 : (stB_at E 0).w = 0 := (st_2a _ ok).2.2.2.2.2.2 rfl
      refine (sum_eq_zero fun y _ => ?_).trans_le zero_le
      rw [w0, stB_FC_zero0 h1b h1d ok (h1a _ ok A x).1 (h1a _ ok A' y).1, stB_oml_zero h1e ok]
      exact stB_T_zero' (E := stB_at E 0) s 0
    | succ i ih =>
      intro hi' s A A' x
      have ok := stB_at_ok hE hi'
      have t := hi i (by omega) K K0 (ih (by omega))
      rw [show ((stB_at E i).L : ℝ) = E.L from rfl, eK] at t
      have t1 := t s A A' x
      rw [stB_ra_at hE (by omega : i ≤ E.j)] at t1
      have ew : (stB_at E (i + 1)).w = (stB_at E i).w + (stB_at E i).Γ := st_wj_succ _ _ _ _ _ _ _
      rw [ew, stB_ra_at hE hi']
      refine le_trans (le_trans (le_of_eq rfl) t1) (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      show 2 * C * (E.ra s * ((E.L : ℝ) ^ (4 * i))⁻¹ * (stB_at E (i + 1)).nv s A * (stB_at E (i + 1)).nv s A') =
        2 * (E.L : ℝ) ^ 4 * C * (E.ra s * ((E.L : ℝ) ^ (4 * (i + 1)))⁻¹ * (stB_at E (i + 1)).nv s A * (stB_at E (i + 1)).nv s A')
      rw [mul_add, pow_add]; field_simp
  have lo : stB_Lo E K := ind E.j le_rfl
  intro s A A' x
  have n1 := stB_nV_nonneg (E.j + 1) (E.Hp s) A
  have n2 := stB_nV_nonneg (E.j + 1) (E.Hp s) A'
  have n3 := stB_nV_nonneg E.j (E.H s) A
  have n4 := stB_nV_nonneg E.j (E.H s) A'
  have r0 := stB_ra_pos hE s
  refine ⟨(lo s A A' x).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · calc _ = K * (E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A * E.nv s A') := rfl
      _ ≤ (2 * (1 + (E.L : ℝ) ^ 4) * C) * (E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A * E.nv s A') := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simp only [K]; nlinarith
      _ = _ := by ring
  · have u := h K K0 lo s A A' x
    rw [eK] at u
    refine u.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ (E.L : ℝ) ^ 4 * C := by positivity
    calc _ ≤ (2 * (1 + (E.L : ℝ) ^ 4) * C) * (E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nvp s A * E.nvp s A') :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
end Rg
