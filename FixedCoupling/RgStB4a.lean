import FixedCoupling.RgStB3b
import FixedCoupling.RgStSpec3
/-!
# Package 2, part 4a: sums, regularity and degree of `W` (Spec2e); the heat operator with `Γ₊` near one block (Spec2i)
-/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open sY_Idx

section reg
variable {L N : ℕ} [NeZero L] {Y Y' : Set (norm_Site 4 (L ^ N))} {F G : st_Fn L N}
theorem stB_reg_mono (h : st_Reg F Y) (hY : Y ⊆ Y') : st_Reg F Y' := ⟨h.smooth, h.even, stB_dep_mono h.dep hY⟩
theorem stB_reg_add (h : st_Reg F Y) (h' : st_Reg G Y) : st_Reg (F + G) Y :=
  ⟨h.smooth.add h'.smooth, fun φ => by simp only [Pi.add_apply, h.even, h'.even], fun φ ψ e => by simp only [Pi.add_apply]; rw [h.dep φ ψ e, h'.dep φ ψ e]⟩
theorem stB_reg_sub (h : st_Reg F Y) (h' : st_Reg G Y) : st_Reg (F - G) Y :=
  ⟨h.smooth.sub h'.smooth, fun φ => by simp only [Pi.sub_apply, h.even, h'.even], fun φ ψ e => by simp only [Pi.sub_apply]; rw [h.dep φ ψ e, h'.dep φ ψ e]⟩
theorem stB_reg_mul (h : st_Reg F Y) (h' : st_Reg G Y) : st_Reg (F * G) Y :=
  ⟨h.smooth.mul h'.smooth, fun φ => by simp only [Pi.mul_apply, h.even, h'.even], stB_dep_mul h.dep h'.dep⟩
theorem stB_reg_smul (h : st_Reg F Y) (a : ℂ) : st_Reg (a • F) Y :=
  ⟨stB_cs h.smooth a, fun φ => by simp only [Pi.smul_apply, h.even], fun φ ψ e => by simp only [Pi.smul_apply]; rw [h.dep φ ψ e]⟩
theorem stB_reg_zero : st_Reg (0 : st_Fn L N) Y := ⟨contDiff_const, fun _ => rfl, fun _ _ _ => rfl⟩
theorem stB_reg_sum {ι : Type*} (s : Finset ι) {F : ι → st_Fn L N} (h : ∀ i ∈ s, st_Reg (F i) Y) : st_Reg (∑ i ∈ s, F i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stB_reg_zero
  | insert i s hi ih => rw [sum_insert hi]; exact stB_reg_add (h i (mem_insert_self _ _)) (ih fun k hk => h k (mem_insert_of_mem hk))
end reg

section alg
variable {E : st_Env}
theorem stB_heat_reg (h1b : Spec1b) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) (c : ℝ) {F : E.Fn} {Y} (hF : mom_pol 20 F) (h : st_Reg F Y) :
    st_Reg (st_heat c C F) Y :=
  ⟨stB_eDl_smooth hC hF.1 _ _, (h1b E hE C C hC hC c F hF).2.2.2 h.even, stB_heat_dep h.dep _ _⟩
theorem stB_heat_pol (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) (c : ℝ) {F : E.Fn} {k} (hF : mom_pol k F) : mom_pol k (st_heat c C F) :=
  stB_eDl_pol hC hF c 10
theorem stB_FC_reg (h1b : Spec1b) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) {A A' : E.Fn} {Y} (hA : mom_pol 5 A) (hA' : mom_pol 5 A')
    (h : st_Reg A Y) (h' : st_Reg A' Y) : st_Reg (st_FC C A A') Y := by
  have p1 := stB_heat_pol hE hC (-(1 / 2)) hA
  have p2 := stB_heat_pol hE hC (-(1 / 2)) hA'
  exact stB_reg_sub (stB_heat_reg h1b hE hC _ (stA_mul (a := 4) (b := 4) (by norm_num) p1 p2)
    (stB_reg_mul (stB_heat_reg h1b hE hC _ (stA_pol_mono (by norm_num) hA) h) (stB_heat_reg h1b hE hC _ (stA_pol_mono (by norm_num) hA') h'))) (stB_reg_mul h h')
theorem stB_VX_pol (h1a : Spec1a) (hE : E.Ok) (A : E.Pot) (s : Finset E.Site) : mom_pol 5 (st_VX A s) := stA_pol_sum _ fun x _ => (h1a E hE A x).1
/-- `F_C[A;·]` of a sum. -/
theorem stB_FC_sum (h1a : Spec1a) (h1c : Spec1c) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) {A : E.Fn} (hA : mom_pol 5 A) (A' : E.Pot) (s : Finset E.Site) :
    st_FC C A (st_VX A' s) = ∑ y ∈ s, st_FC C A (st_Vx A' y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have z : mom_pol 5 (0 : E.Fn) := stA_pol_z 5
    have := ((h1c E hE C hC 0 1 0 0 A (stA_pol_z _) (stA_pol_z _)).2 z z hA).2
    simp only [st_VX, sum_empty]
    simpa using this
  | insert i s hi ih =>
    have := ((h1c E hE C hC 0 1 (st_Vx A' i) (st_VX A' s) A (stA_pol_mono (by norm_num) (h1a E hE A' i).1) (stA_pol_mono (by norm_num) (stB_VX_pol h1a hE A' s))).2
      (h1a E hE A' i).1 (stB_VX_pol h1a hE A' s) hA).2
    rw [sum_insert hi, ← ih]
    simp only [one_smul] at this
    rw [← this, st_VX, sum_insert hi]; rfl
theorem stB_FC_sum' (h1a : Spec1a) (h1c : Spec1c) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) {A : E.Fn} (hA : mom_pol 5 A) (A' : E.Pot) (s : Finset E.Site) :
    st_FC C (st_VX A' s) A = ∑ y ∈ s, st_FC C (st_Vx A' y) A := by
  have e : ∀ B : E.Fn, st_FC C B A = st_FC C A B := fun B => by simp only [st_FC, mul_comm]
  simp only [e]; exact stB_FC_sum h1a h1c hE hC hA A' s

theorem stB_oml_pol (h1a : Spec1a) (hE : E.Ok) {k} (hk : 5 ≤ k) {F : E.Fn} (hF : mom_pol k F) (x) : mom_pol k (st_oml x F) := by
  rw [st_oml, sub_eq_add_neg, ← neg_one_smul ℂ]
  exact stA_pol_add hF (stA_pol_smul (stA_pol_mono hk (h1a E hE _ x).1) _)
theorem stB_oml_reg (h1a : Spec1a) (hE : E.Ok) {F : E.Fn} {Y : Set E.Site} (hF : st_Reg F Y) (x) (hx : stB_ball 1 x ⊆ Y) : st_Reg (st_oml x F) Y :=
  stB_reg_sub hF (stB_reg_mono (h1a E hE _ x).2 hx)

/-- The sum over `y` of the pieces in the range depends on a ball. -/
theorem stB_FCsum_reg (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) (hE : E.Ok) {C : st_Cov E.L E.N} (hC : C.PosSemidef) {r : ℝ} (r0 : 0 ≤ r)
    (hR : st_Range C r) (A A' : E.Pot) (x) : st_Reg (st_FC C (st_Vx A x) (st_VX A' univ)) (stB_ball (r + 3) x) := by
  rw [stB_FC_sum h1a h1c hE hC (h1a E hE A x).1]
  refine stB_reg_sum _ fun y _ => ?_
  by_cases hy : y ∈ stB_ball (r + 2) x
  · refine stB_FC_reg h1b hE hC (h1a E hE A x).1 (h1a E hE A' y).1 (stB_reg_mono (h1a E hE A x).2 (stB_ball_mono (by linarith) x))
      (stB_reg_mono (h1a E hE A' y).2 fun z hz => ?_)
    exact stB_ball_mono (by linarith) x (stB_ball_tri hy hz)
  · rw [stB_FC_zero h1b h1d hE hC (h1a E hE A x).1 (h1a E hE A' y).1 (h1a E hE A x).2.dep (h1a E hE A' y).2.dep (stB_far hR hy)]
    exact stB_reg_zero
theorem stB_Rw (hE : E.Ok) : st_Range (E.w + E.Γ) ((E.L : ℝ) ^ (E.j + 1) / 2) := fun x y h => by
  obtain ⟨-, -, -, -, R1, R2, -⟩ := st_2a E hE
  have L1 : (1:ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have : (E.L : ℝ) ^ E.j ≤ (E.L : ℝ) ^ (E.j + 1) := pow_le_pow_right₀ L1 (by omega)
  obtain ⟨i, hi⟩ := h
  rw [Matrix.add_apply, R1 x y ⟨i, hi⟩, R2 x y ⟨i, by linarith⟩, add_zero]
end alg

theorem st_2e (h1a : Spec1a) (h1b : Spec1b) (h1c : Spec1c) (h1d : Spec1d) : Spec2e := by
  intro E hE A A' x
  obtain ⟨hΓ, hw, -, -, R1, R2, -⟩ := st_2a E hE
  have hN := stB_hjN hE
  have L1 : (1:ℝ) ≤ E.L := by exact_mod_cast NeZero.pos E.L
  have P : ∀ {C : st_Cov E.L E.N}, C.PosSemidef → mom_pol 7 (st_Wb C A A' x) := fun hC =>
    stA_pol_smul (stB_oml_pol h1a hE (by norm_num) (stB_FC_pol hC (h1a E hE A x).1 (stB_VX_pol h1a hE A' univ)) x) _
  have Q : ∀ {C : st_Cov E.L E.N} (i : ℕ), i ≤ E.N → C.PosSemidef → st_Range C ((E.L : ℝ) ^ i / 2) →
      st_Reg (st_Wb C A A' x) (st_nb 15 (st_bk i x : st_Blk E.L E.N i)) := fun {C} i hi hC R => by
    have l1 : (1:ℝ) ≤ (E.L : ℝ) ^ i := one_le_pow₀ L1
    refine stB_reg_smul (stB_oml_reg h1a hE (stB_reg_mono (stB_FCsum_reg h1a h1b h1c h1d hE hC (by positivity) R A A' x)
      (stB_ball_nb hi 15 (by push_cast; linarith) x)) x (stB_ball_nb hi 15 (by push_cast; linarith) x)) _
  exact ⟨P hw, P (hw.add hΓ), Q _ (by omega) hw R2, Q _ hN (hw.add hΓ) (stB_Rw hE)⟩

/-- The heat operator near one block: bounded, and close to the identity. -/
theorem stB_heat_near : st_lvl0 fun E C => E.Ok ∧ (∀ s, E.ra s ≤ 1) ∧ ∀ (s : Bool) (c : ℝ), |c| ≤ 1 → ∀ (b : E.Bk) (F : E.Fn), norm_Dep F (st_nb 16 b) → ∀ φ,
    (mom_pol 9 F → E.T' s (st_heat c E.Γ F) φ ≤ ENNReal.ofReal C * E.T' s F φ) ∧
    (mom_pol 9 F → E.T' s (st_heat c E.Γ F - F) φ ≤ ENNReal.ofReal (C * E.ra s) * E.T' s F φ) ∧
    (mom_pol 9 F → C ≤ E.L → E.T' s (st_heat c E.Γ F - F) φ ≤ ENNReal.ofReal (C / E.L * E.ra s) * E.T' s F φ) := by
  refine st_lvl0_mono (fun C => (Real.exp 64 + 9 * 65 ^ 9) * C) (fun C h => ?_) ?_ (st_lvl0_and stB_moments stB_ra)
  · have := Real.exp_pos 64; nlinarith
  rintro E hE C hC ⟨⟨C₁, l1, c1, h1⟩, -, -, -, -, hr⟩
  refine ⟨hE, hr, fun s c hc b F dF φ => ?_⟩
  have hΓ := (st_2a E hE).1
  have e0 := Real.exp_pos 64
  have r0 := stB_ra_pos hE s
  have L0 := stB_Lpos hE
  obtain ⟨m1, m2⟩ := (h1 s b b _).2 (Set.subset_union_left (s := st_nb 16 b) (t := st_nb 16 b))
  obtain ⟨n1, n2⟩ := (h1 s b b _).1 (subset_refl (st_nb 16 b))
  rw [one_mul] at m2
  have dH : norm_Dep (st_heat c E.Γ F) (st_nb 16 b) := stB_heat_dep dF _ _
  have dS : norm_Dep (st_heat c E.Γ F - F) (st_nb 16 b) := fun φ ψ e => by simp only [Pi.sub_apply]; rw [dH φ ψ e, dF φ ψ e]
  refine ⟨fun hF => ?_, fun hF => ?_, fun hF hL => ?_⟩
  · have := mom_eDl_T hΓ (k := 8) hF r0 m1 m2 φ c 10
    rw [← stB_T_p E s hF.1 dF, ← stB_T_p E s (stB_heat_pol hE hΓ c hF).1 dH]
    refine this.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    calc Real.exp (|c| * (((8 : ℕ) : ℝ) ^ 2 * E.ra s)) ≤ Real.exp 64 := by
          refine Real.exp_le_exp.2 ?_
          have := hr s
          have : |c| * E.ra s ≤ 1 := mul_le_one₀ hc r0.le this
          push_cast; linarith
      _ ≤ _ := by nlinarith
  · have := stB_heat_sub_gen 9 hΓ r0 (hr s) m1 m2 (k := 8) hF hc φ
    rw [← stB_T_p E s hF.1 dF, ← stB_T_p E s (F := st_heat c E.Γ F - F) ((stB_heat_pol hE hΓ c hF).1.sub hF.1) dS]
    refine this.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine mul_le_mul_of_nonneg_right ?_ r0.le
    push_cast; nlinarith
  · have hL' : C ≤ E.L := by refine le_trans ?_ hL; nlinarith
    have t0 : 0 < C₁ / E.L * E.ra s := by positivity
    have t1 : C₁ / E.L * E.ra s ≤ 1 := mul_le_one₀ ((div_le_one L0).2 (c1.trans hL')) r0.le (hr s)
    have := stB_heat_sub_gen 9 hΓ t0 t1 n1 n2 (k := 8) hF hc φ
    rw [← stB_T_p E s hF.1 dF, ← stB_T_p E s (F := st_heat c E.Γ F - F) ((stB_heat_pol hE hΓ c hF).1.sub hF.1) dS]
    refine this.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    calc _ = (9 * 65 ^ 9) * C₁ / E.L * E.ra s := by push_cast; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ L0.le) r0.le
        exact mul_le_mul (by linarith) c1 (by linarith) (by positivity)

/-- `T'(A_x)` at zero. -/
theorem stB_T0 (h1j : Spec1j) : st_lvl0 fun E C => ∀ (s : Bool) (A : E.Pot) (x : E.Site),
    E.T' s (st_Vx A x) 0 ≤ ENNReal.ofReal (C * (((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A)) := by
  refine st_lvl0_mono id (fun _ h => h) (fun E hE C hC h s A x => ?_) h1j
  have := ((h s).2 A 0).1 (st_bk E.j x) x ((st_mem_bl (by have := stB_hjN hE; omega)).2 rfl)
  rw [stB_ph0] at this
  simpa only [add_zero, one_pow, mul_one, mul_assoc, id] using this

/-- The change of the coefficients under the heat operator. -/
theorem stB_heat_coef (h1a : Spec1a) (h1b : Spec1b) (h1e : Spec1e) (h1j : Spec1j) (h3j : Spec3j) : st_lvl0 fun E C => ∀ (s : Bool) (c : ℝ), |c| ≤ 1 →
    ∀ A : E.Pot, E.nv s (fun x => st_locx x (st_heat c E.Γ (st_Vx A x) - st_Vx A x)) ≤ C * E.ra s * E.nv s A ∧
      (C ≤ E.L → E.nv s (fun x => st_locx x (st_heat c E.Γ (st_Vx A x) - st_Vx A x)) ≤ C / E.L * E.nv s A) := by
  refine st_lvl0_mono (fun C => C ^ 3) (fun C h => one_le_pow₀ h) ?_ (st_lvl0_and (st_lvl0_and stB_heat_near (stB_T0 h1j)) h3j)
  rintro E hE C hC ⟨⟨C₁, l1, c1, ⟨C₂, l2, c2, -, hr, h2⟩, C₃, l3, c3, h3⟩, C₄, l4, c4, h4⟩ s c hc A
  have hN := stB_hjN hE
  have hΓ := (st_2a E hE).1
  have L0 := stB_Lpos hE
  have n0 : 0 ≤ E.nv s A := stB_nV_nonneg _ _ _
  have r0 := stB_ra_pos hE s
  have L4 : (0:ℝ) < (E.L : ℝ) ^ (4 * E.j) := by positivity
  have key : ∀ t : ℝ, 0 ≤ t → (∀ x, E.T' s (st_heat c E.Γ (st_Vx A x) - st_Vx A x) 0 ≤ ENNReal.ofReal t * E.T' s (st_Vx A x) 0) →
      E.nv s (fun x => st_locx x (st_heat c E.Γ (st_Vx A x) - st_Vx A x)) ≤ C ^ 2 * t * E.nv s A := fun t t0 H => by
    refine stB_nV_le _ (stB_H_pos hE s) _ (by positivity) fun x S => ?_
    have p := (h1a E hE A x).1
    have g1 : st_Reg (st_Vx A x) (st_nb 15 (st_bk E.j x : E.Bk)) := stB_reg_mono (h1a E hE A x).2 (stB_ball1 hE (by norm_num) x)
    have g2 := stB_reg_sub (stB_heat_reg h1b hE hΓ c (stA_pol_mono (by norm_num) p) g1) g1
    have g3 := (h4 E.j (by omega) x _ g2 (E.H s) (by exact_mod_cast stB_H_pos hE s) (t * (C₃ * (((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A))) (by positivity) (by
      refine (H x).trans ((mul_le_mul_right (h3 s A x) _).trans ?_)
      rw [← ENNReal.ofReal_mul t0])).1 S
    calc _ = (E.L : ℝ) ^ (4 * E.j) * (st_fac S * (E.H s : ℝ) ^ sY_deg S / ((E.L : ℝ) ^ E.j) ^ sY_dif S * ‖st_locx x (st_heat c E.Γ (st_Vx A x) - st_Vx A x) S‖) := by
          unfold st_w; ring
      _ ≤ (E.L : ℝ) ^ (4 * E.j) * (C₄ * (t * (C₃ * (((E.L : ℝ) ^ (4 * E.j))⁻¹ * E.nv s A)))) := mul_le_mul_of_nonneg_left g3 L4.le
      _ = C₄ * C₃ * t * E.nv s A := by field_simp
      _ ≤ _ := by
        have : C₄ * C₃ ≤ C ^ 2 := by rw [sq]; exact mul_le_mul c4 (c3.trans c1) (by linarith) (by linarith)
        gcongr
  have q := fun x => (h2 s c hc (st_bk E.j x) (st_Vx A x) (stB_dep_mono (h1a E hE A x).2.dep (stB_ball1 hE (by norm_num) x)) 0)
  have c2' : C₂ ≤ C := c2.trans c1
  constructor
  · refine (key (C₂ * E.ra s) (by positivity) fun x => (q x).2.1 (stA_pol_mono (by norm_num) (h1a E hE A x).1)).trans ?_
    calc _ ≤ C ^ 2 * (C * E.ra s) * E.nv s A := by gcongr
      _ = _ := by ring
  · intro hL
    have hL' : C₂ ≤ E.L := by
      refine le_trans (c2'.trans ?_) hL
      calc C = C ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hC (by norm_num)
    refine (key (C₂ / E.L * E.ra s) (by positivity) fun x => (q x).2.2 (stA_pol_mono (by norm_num) (h1a E hE A x).1) hL').trans ?_
    calc _ ≤ C ^ 2 * (C / E.L * 1) * E.nv s A := by gcongr; exact hr s
      _ = _ := by ring

theorem st_2i (h1a : Spec1a) (h1b : Spec1b) (h1e : Spec1e) (h1j : Spec1j) (h3j : Spec3j) : Spec2i := by
  refine stB_lvl0_imp ?_ (st_lvl0_L (fun C _ _ _ => ⌈C⌉₊) (st_lvl0_and stB_heat_near (stB_heat_coef h1a h1b h1e h1j h3j)))
  rintro E hE C hC ⟨⟨⟨C₁, l1, c1, -, -, h1⟩, C₂, l2, c2, h2⟩, hL⟩ s c hc
  have hL' : C ≤ E.L := (Nat.le_ceil C).trans (by exact_mod_cast hL)
  have hc' : |c| ≤ 1 := by rcases hc with rfl | rfl <;> norm_num [abs_of_pos, abs_neg]
  have L0 := stB_Lpos hE
  have hΓ := (st_2a E hE).1
  refine ⟨fun A => ?_, fun b F hF dF => ?_⟩
  · have n0 : 0 ≤ E.nv s A := stB_nV_nonneg _ _ _
    have := (h2 s c hc' A).2 (c2.trans hL')
    have e : (fun x => st_locx x (st_heat c E.Γ (st_Vx A x))) = (fun x => st_locx x (st_heat c E.Γ (st_Vx A x) - st_Vx A x)) + A := by
      funext x
      have hF := (h1a E hE A x).1
      have hs := (stB_heat_pol hE hΓ c hF).1.sub hF.1
      have := (h1e E hE x).2.1 1 (st_heat c E.Γ (st_Vx A x) - st_Vx A x) (st_Vx A x) hs.contDiffAt hF.1.contDiffAt
      rw [one_smul, one_smul, sub_add_cancel, (h1e E hE x).1 A] at this
      exact this
    have tri : ∀ U V : E.Pot, E.nv s (U + V) ≤ E.nv s U + E.nv s V := fun U V => by
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      show ‖_‖ = ‖_‖
      congr 1; funext x S; simp [mul_add]
    rw [e]
    refine (tri _ _).trans ?_
    have : C₂ / E.L * E.nv s A ≤ 1 * E.nv s A := by gcongr; exact (div_le_one L0).2 (c2.trans hL')
    linarith
  · refine ((h1 s c hc' b F (stB_dep_mono dF fun x hx => ?_) 0).1 hF).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal c1) _)
    have hN : E.j ≤ E.N := by have := stB_hjN hE; omega
    rw [st_mem_nb hN] at hx ⊢
    rw [bnd_mem_box] at hx ⊢
    obtain ⟨z, hz, h⟩ := hx
    exact ⟨z, fun i => (hz i).trans (by push_cast), h⟩
end Rg
