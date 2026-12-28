import FixedCoupling.RgStB3a
import FixedCoupling.RgStShare2
/-!
# Package 2, part 3b: `F_Γ[A_x;A'_y]` for one pair of sites, vanishing outside the range, and Spec2c
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

theorem stB_fam_FC {L N : ℕ} [NeZero L] (C : st_Cov L N) (A A' : st_Fn L N) : st_FC C A A' = stB_fam C A A' 1 - A * A' := rfl
theorem stB_FC_pol {L N : ℕ} [NeZero L] {C : st_Cov L N} (hC : C.PosSemidef) {A A' : st_Fn L N} (hA : mom_pol 5 A) (hA' : mom_pol 5 A') :
    mom_pol 7 (st_FC C A A') := stB_diff_pol hC hA hA'
theorem stB_FC_dep {L N : ℕ} [NeZero L] {C : st_Cov L N} {A A' : st_Fn L N} {Y} (hA : norm_Dep A Y) (hA' : norm_Dep A' Y) :
    norm_Dep (st_FC C A A') Y := by
  have h1 : norm_Dep (st_heat (1 / 2) C (st_heat (-(1 / 2)) C A * st_heat (-(1 / 2)) C A')) Y :=
    stB_heat_dep (stB_dep_mul (stB_heat_dep hA _ _) (stB_heat_dep hA' _ _)) _ _
  have h2 : norm_Dep (A * A') Y := stB_dep_mul hA hA'
  intro φ ψ e
  simp only [st_FC, Pi.sub_apply]; rw [h1 φ ψ e, h2 φ ψ e]

section one
variable {E : st_Env}
theorem stB_ph0 (s : Bool) (Y : Set E.Site) : E.ph s Y 0 = 0 := map_zero _
theorem stB_php0 (s : Bool) (Y : Set E.Site) : E.php s Y 0 = 0 := map_zero _
theorem stB_hjN (hE : E.Ok) : E.j + 1 ≤ E.N := by have := hE.sc.hj; omega
theorem stB_L1 : (1:ℝ) ≤ (E.L : ℝ) ^ E.j := one_le_pow₀ (by exact_mod_cast NeZero.pos E.L)
theorem stB_ball1 (hE : E.Ok) {k : ℕ} (hk : 1 ≤ k) (x : E.Site) : stB_ball 1 x ⊆ st_nb k (st_bk E.j x : E.Bk) :=
  stB_ball_nb (by have := stB_hjN hE; omega) k (by
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have := stB_L1 (E := E); nlinarith) x

/-- `F_C[A;A'] = Cov[θ e^{-½Δ}A; θ e^{-½Δ}A']`, which vanishes when `C` does not connect the two sets. -/
theorem stB_FC_zero (h1b : Spec1b) (h1d : Spec1d) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) {A A' : E.Fn}
    (hA : mom_pol 5 A) (hA' : mom_pol 5 A') {Y Y' : Set E.Site} (dA : norm_Dep A Y) (dA' : norm_Dep A' Y')
    (h : ∀ x ∈ Y, ∀ y ∈ Y', C x y = 0) : st_FC C A A' = 0 := by
  obtain ⟨p1, -, i1, -⟩ := h1b E hE C C hC hC (1 / 2) A (stA_pol_mono (by norm_num) hA)
  obtain ⟨p1', -, i1', -⟩ := h1b E hE C C hC hC (1 / 2) A' (stA_pol_mono (by norm_num) hA')
  have q1 := (h1b E hE C C hC hC (-(1 / 2)) A (stA_pol_mono (by norm_num) hA)).1 5 (by norm_num) hA
  have q1' := (h1b E hE C C hC hC (-(1 / 2)) A' (stA_pol_mono (by norm_num) hA')).1 5 (by norm_num) hA'
  obtain ⟨d1, d2⟩ := h1d E hE C hC
  have e := d2 _ _ q1 q1'
  rw [d1 _ (stA_pol_mono (by norm_num) q1), d1 _ (stA_pol_mono (by norm_num) q1'), i1, i1'] at e
  rw [← e]
  funext φ
  have D : norm_Dep (st_heat (-(1 / 2)) C A) Y := stB_heat_dep dA _ _
  have D' : norm_Dep (st_heat (-(1 / 2)) C A') Y' := stB_heat_dep dA' _ _
  classical
  -- the two factors as functions of the restrictions
  let ex : ∀ Z : Set E.Site, (Z → ℝ) → E.Fld := fun Z u x => if h : x ∈ Z then u ⟨x, h⟩ else 0
  have hex : ∀ Z, Measurable (ex Z) := fun Z => by
    refine measurable_pi_iff.2 fun x => ?_
    by_cases h : x ∈ Z
    · simpa only [ex, h, dite_true] using measurable_pi_apply (⟨x, h⟩ : Z)
    · simpa only [ex, h, dite_false] using measurable_const
  let Ys : Bool → Set E.Site := fun b => if b then Y else Y'
  let G : Bool → E.Fn := fun b => if b then st_heat (-(1 / 2)) C A else st_heat (-(1 / 2)) C A'
  have hG : ∀ b, Continuous (G b) := fun b => by cases b <;> [exact q1'.1.continuous; exact q1.1.continuous]
  have dG : ∀ b, norm_Dep (G b) (Ys b) := fun b => by cases b <;> [exact D'; exact D]
  have hs : ∀ i k : Bool, i ≠ k → ∀ x ∈ Ys i, ∀ y ∈ Ys k, C x y = 0 := by
    intro i k hik x hx y hy
    cases i <;> cases k
    · exact absurd rfl hik
    · have := h y hy x hx
      rw [← this]; have t := hC.1.apply x y; simpa using t.symm
    · exact h x hx y hy
    · exact absurd rfl hik
  have := st_gauss_prod hC Ys hs (fun b u => G b (φ + ex (Ys b) u)) (fun b => (hG b).measurable.comp (measurable_const.add (hex _)))
  have key : ∀ b (ζ : EuclideanSpace ℝ E.Site), G b (φ + ex (Ys b) fun x => ζ x) = G b (φ + WithLp.ofLp ζ) := fun b ζ => dG b _ _ fun x hx => by
    simp only [Pi.add_apply, ex, hx, dite_true]
  simp only [key, Fintype.prod_bool] at this
  show (∫ ζ, _ ∂_) - (∫ ζ, _ ∂_) * (∫ ζ, _ ∂_) = (0 : ℂ)
  rw [sub_eq_zero]; exact this

theorem stB_far {C : st_Cov E.L E.N} {r : ℝ} (hR : st_Range C r) {x y : E.Site} (h : y ∉ stB_ball (r + 2) x) :
    ∀ u ∈ stB_ball 1 x, ∀ v ∈ stB_ball 1 y, C u v = 0 := fun u hu v hv => by
  refine hR u v ?_
  by_contra hc
  push Not at hc
  have h1 : v ∈ stB_ball r u := fun i => (hc i).le
  exact h (stB_ball_mono (by linarith) x (stB_ball_tri (stB_ball_tri hu h1) (stB_ball_symm hv)))
end one

/-- **The contraction bound for the model.** -/
theorem stB_FCbd : st_lvl0 fun E C => E.Ok ∧ (∀ s, E.ra s ≤ 1) ∧ ∀ (s : Bool) (b b' : E.Bk) (Y : Set E.Site), Y ⊆ st_nb 16 b ∪ st_nb 16 b' →
    ∀ A A' : E.Fn, mom_pol 5 A → mom_pol 5 A' → norm_Dep A Y → norm_Dep A' Y → ∀ φ,
      E.T' s (st_FC E.Γ A A') φ ≤ ENNReal.ofReal (C * E.ra s) * E.T' s A φ * E.T' s A' φ := by
  obtain ⟨C, hC, H⟩ := stB_diff_T
  refine st_lvl0_mono (fun _ => C) (fun _ _ => hC) ?_ (st_lvl0_and stB_moments stB_ra)
  rintro E hE C₁ hC₁ ⟨⟨C₂, l2, c2, h2⟩, C₃, l3, c3, -, h3⟩
  refine ⟨hE, h3, fun s b b' Y hY A A' hA hA' dA dA' φ => ?_⟩
  have hΓ := (st_2a E hE).1
  obtain ⟨m1, m2⟩ := (h2 s b b' Y).2 hY
  rw [one_mul] at m2
  have := H hΓ (stB_ra_pos hE s) (h3 s) m1 m2 hA hA' φ
  rw [← stB_T_p E s hA.1 dA, ← stB_T_p E s hA'.1 dA', ← stB_T_p E s (stB_FC_pol hΓ hA hA').1 (stB_FC_dep dA dA')]
  exact this

/-- One pair of sites, at zero field. -/
theorem stB_pair (h1a : Spec1a) (h1b : Spec1b) (h1d : Spec1d) (h1j : Spec1j) : st_lvl0 fun E C => E.Ok ∧ (∀ s, E.ra s ≤ 1) ∧ ∀ (s : Bool) (A A' : E.Pot) x y,
    E.T' s (st_FC E.Γ (st_Vx A x) (st_Vx A' y)) 0 ≤
      ENNReal.ofReal (C * E.ra s * (((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A) * (((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A')) ∧
    (y ∉ stB_ball ((E.L : ℝ) ^ (E.j + 1) / 2 + 2) x → st_FC E.Γ (st_Vx A x) (st_Vx A' y) = 0) := by
  refine st_lvl0_mono (fun C => C ^ 3) (fun C h => one_le_pow₀ h) ?_ (st_lvl0_and stB_FCbd h1j)
  rintro E hE C hC ⟨⟨C₂, l2, c2, -, hr, h2⟩, C₃, l3, c3, h3⟩
  refine ⟨hE, hr, fun s A A' x y => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := h1a E hE A x
    obtain ⟨b1, b2⟩ := h1a E hE A' y
    have hN := stB_hjN hE
    have t := h2 s (st_bk E.j x) (st_bk E.j y) _ (Set.union_subset_union (stB_ball1 hE (by norm_num) x) (stB_ball1 hE (by norm_num) y)) _ _ a1 b1
      (stB_dep_mono a2.dep Set.subset_union_left) (stB_dep_mono b2.dep Set.subset_union_right) 0
    have p : ∀ (B : E.Pot) (z : E.Site), E.T' s (st_Vx B z) 0 ≤ ENNReal.ofReal (C₃ * (((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s B)) := fun B z => by
      have := ((h3 s).2 B 0).1 (st_bk E.j z) z ((st_mem_bl (by omega)).2 rfl)
      rw [stB_ph0] at this
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      have := stB_nV_nonneg E.j (E.H s) B
      have := stB_Lpos hE
      simp only [add_zero, one_pow, mul_one, mul_assoc]
      exact le_rfl
    refine t.trans ((mul_le_mul' (mul_le_mul' le_rfl (p A x)) (p A' y)).trans ?_)
    have := stB_nV_nonneg E.j (E.H s) A
    have := stB_nV_nonneg E.j (E.H s) A'
    have := stB_Lpos hE
    have := stB_ra_pos hE s
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ C * E.ra s * (C * (((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A)) * (C * (((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A')) := by gcongr
      _ = _ := by ring
  · obtain ⟨hΓ, -, -, -, R, -⟩ := st_2a E hE
    exact stB_FC_zero h1b h1d hE hΓ (h1a E hE A x).1 (h1a E hE A' y).1 (h1a E hE A x).2.dep (h1a E hE A' y).2.dep (stB_far R h)

/-- A sum over the sites in the range. -/
theorem stB_count {E : st_Env} {r : ℕ} {R : ℝ} (hr : R ≤ r) (x : E.Site) {f : E.Site → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y, f y ≤ ENNReal.ofReal M) (h0 : ∀ y, y ∉ stB_ball R x → f y = 0) : ∑ y, f y ≤ ENNReal.ofReal ((2 * r + 1 : ℕ) ^ 4 * M) := by
  classical
  rw [← sum_filter_of_ne (p := fun y => y ∈ stB_ball R x) fun y _ hy => by by_contra hc; exact hy (h0 y hc)]
  have hc := stB_ball_card r x (univ.filter fun y => y ∈ stB_ball R x) fun y hy => stB_ball_mono hr x (mem_filter.1 hy).2
  refine (sum_le_card_nsmul _ _ _ fun y _ => h y).trans ?_
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast]
  gcongr
theorem stB_T_zero' {E : st_Env} (s : Bool) (φ : E.Fld) : E.T' s 0 φ = 0 := stB_T_zero _ _

theorem st_2c (h1a : Spec1a) (h1b : Spec1b) (h1d : Spec1d) (h1j : Spec1j) : Spec2c := by
  refine st_lvl1_mono (fun _ _ _ _ L _ _ _ C => 2401 * (1 + (L : ℝ) ^ 4) * C) (fun _ _ _ _ L _ _ _ C h => ?_) ?_ (st_lvl01 (stB_pair h1a h1b h1d h1j))
  · have : (0:ℝ) ≤ (L:ℝ) ^ 4 := by positivity
    nlinarith
  rintro E hE C hC ⟨-, -, h⟩ s A A' x
  have := stB_nV_nonneg E.j (E.H s) A
  have := stB_nV_nonneg E.j (E.H s) A'
  have hL := stB_Lpos hE
  have := stB_ra_pos hE s
  have L1 : (1:ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have L1' : (1:ℝ) ≤ (E.L : ℝ) ^ (E.j + 1) := one_le_pow₀ L1
  refine (stB_count (r := E.L ^ (E.j + 1) + 2) (R := (E.L : ℝ) ^ (E.j + 1) / 2 + 2) (by push_cast; linarith) x (by positivity) (fun y => (h s A A' x y).1)
    fun y hy => by rw [(h s A A' x y).2 hy]; exact stB_T_zero' s 0).trans (ENNReal.ofReal_le_ofReal ?_)
  have e : ((2 * (E.L ^ (E.j + 1) + 2) + 1 : ℕ) : ℝ) ^ 4 ≤ (7 * (E.L : ℝ) ^ (E.j + 1)) ^ 4 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    push_cast; linarith
  calc _ ≤ (7 * (E.L : ℝ) ^ (E.j + 1)) ^ 4 * (C * E.ra s * (((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A) * (((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A')) := by gcongr
    _ = 2401 * ((E.L : ℝ) ^ 4) * C * E.ra s * ((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A * E.nv s A' := by
      have : (E.L : ℝ) ^ (4 * E.j) ≠ 0 := by positivity
      field_simp; ring
    _ ≤ _ := by gcongr; linarith
end Rg
