import FixedCoupling.RgFlC3
import FixedCoupling.RgFlA3
/-!
# Packages F3, F4, part 4: constancy, symmetry, reality, and the heat operator at one site
`flC_const`: a constant potential and an activity that is symmetric under translations by blocks give a constant `V₊` (the argument of `st_T_bg`, without the
condition `no_gv`, which fails along the linear flow). `flC_EVx`: `E₊θ` at one site, factor 2 (`Spec2i`).
-/
open Finset MeasureTheory
open scoped NNReal ContDiff
set_option linter.unusedSectionVars false
namespace Rg
open sY_Idx
variable {E : fl_Par} {j : ℕ}

/-- Symmetry under the translations that preserve the blocks. -/
def flC_Sy {L N j : ℕ} [NeZero L] (K : st_Act L N j) : Prop := ∀ t : Fin 4 → ℤ, (∀ i, ∃ c : ℤ, t i = c * (L : ℤ) ^ j) → st_SymK (stF_tr t) K K

theorem flC_sy_bg {L N j : ℕ} [NeZero L] (hj : j ≤ N) {K : st_Act L N j} (h : ∀ T, st_pres L N j T → st_SymK T K K) : flC_Sy K := fun t ht =>
  h _ (stF_good hj fun i => Or.inl ⟨rfl, ht i⟩)
theorem flC_sy_comb {L N j : ℕ} [NeZero L] {K k : st_Act L N j} (h : flC_Sy K) (h' : flC_Sy k) (w : ℂ) : flC_Sy (K + w • k) := fun t ht X hX φ => by
  have a := h t ht X hX φ; have b := h' t ht X hX φ
  simp only [Pi.add_apply, Pi.smul_apply, a, b]

theorem flC_const (h : flC_S E j) (γ : ℂ) {V : E.Pot} {K : E.Act j} (hV : ∀ x y, V x = V y) (aK : st_Adm K) (hs : flC_Sy K) (x y : E.Site) :
    st_oV (E.w j) (E.Γ j) γ V K x = st_oV (E.w j) (E.Γ j) γ V K y := by
  have h1a : Spec1a := st_1a
  have h2a : Spec2a := st_2a
  have h2e : Spec2e := st_2e h1a st_1b st_1c st_1d
  have h3i : Spec3i := st_3i st_6s
  have h5d : Spec5d := st_5d
  have hE := flC_envOk h
  set E' := flC_env E j with hE'
  have hj : j ≤ E.N := by have := h.hj; omega
  have sVV : ∀ t, st_SymV (stF_tr t) V V := fun t x S => by
    rw [stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul, hV _ x]
  set k := st_K0 K with hk
  set A := st_Vh (E.w j) V k with hA
  have sA : ∀ t : Fin 4 → ℤ, (∀ i, ∃ c : ℤ, t i = c * (E.L : ℤ) ^ j) → st_SymV (stF_tr t) A A := fun t ht => by
    have hT : st_pres E.L E.N j (stF_tr t) := stF_good hj fun i => Or.inl ⟨rfl, ht i⟩
    obtain ⟨τ, h⟩ := stF_tau_exists hj hT
    exact (stF_6h (E := E') h1a h2a h2e h3i h5d hE hT h (stF_K0_adm aK) (sVV t) (stF_SymK0 (hs t ht))).2.2.1
  have cA : ∀ x, A x = A 0 := fun x => by
    let b : E.Blk j := st_bk j x
    let t : Fin 4 → ℤ := fun i => ((b i).val : ℤ) * (E.L : ℤ) ^ j
    have e : st_act (stF_tr t) (0 : E.Site) = st_cor b := by
      funext i; simp [t, st_act, stF_tr, st_cor, mom_pr, st_co, mul_comm]
    have h1 : A (st_cor b) = A 0 := by
      funext S
      have := sA t (fun i => ⟨_, rfl⟩) 0 S
      rwa [e, stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul] at this
    rw [← h1]
    simp only [hA, st_Vh, Pi.sub_apply]
    rw [hV x (st_cor b), stF_Q_blk _ _ _ (stF_bk_cor hj b).symm]
  set U := st_U (E.w j) (E.Γ j) V k with hU
  have cU : ∀ x, U x = U 0 := fun x => by
    have h : st_SymV (stF_tr fun i => ((x i).val : ℤ)) A A := fun y S => by
      rw [cA, cA y, stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul]
    have h : st_SymV (stF_tr fun i => ((x i).val : ℤ)) U U :=
      stF_SymV_sub _ (stF_EV_sym (E := E') _ h1a h2a h5d hE h) (stF_PP_sym (E := E') _ h1a h2a h2e h5d hE h)
    funext S
    have := h 0 S
    rw [stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul] at this
    rw [← this]; congr 1
    funext i; simp [st_act, stF_tr]
  have key : ∀ x, st_oV (E.w j) (E.Γ j) γ V K x = st_oV (E.w j) (E.Γ j) γ V K 0 := fun x => by
    funext S
    show U x S - st_cst U x S - st_gN γ x S = U 0 S - st_cst U 0 S - st_gN γ 0 S
    simp only [st_cst, cU x, st_gN]
  rw [key x, key y]

theorem flC_symK (h : flC_S E j) (γ : ℂ) {V : E.Pot} {K : E.Act j} (hV : ∀ x y, V x = V y) (aK : st_Adm K) (hs : flC_Sy K) :
    flC_Sy (st_oK (E.w j) (E.Γ j) γ V K) := fun t ht => by
  have ht' : ∀ i, ∃ c : ℤ, t i = c * (E.L : ℤ) ^ j := fun i => by
    obtain ⟨c, hc⟩ := ht i; exact ⟨c * E.L, by rw [hc, pow_succ]; ring⟩
  have sVV : st_SymV (stF_tr t) V V := fun x S => by rw [stF_lab_id rfl, stF_sg_tr, Complex.ofReal_one, one_mul, hV _ x]
  exact (flA_specs.2.2.2.2.1 (flC_env E j) (flC_envOk h) γ (stF_tr t) (stF_good (by have := h.hj; show j ≤ E.N; omega) fun i => Or.inl ⟨rfl, ht' i⟩)
    (stF_good h.hj fun i => Or.inl ⟨rfl, ht i⟩) V V K K aK aK sVV (hs t ht')).2.2

/-! ### The heat operator at a site -/
/-- The bound at one site. -/
def flC_P (E : fl_Par) (j : ℕ) (V : E.Pot) (x : E.Site) (a : ℝ) : Prop := ∀ S, S ≠ one → st_w E.L j (E.ℓ j) S * ‖V x S‖ ≤ a
def flC_EVb (E : fl_Par) (j : ℕ) : Prop := ∀ (V : E.Pot) x a, 0 ≤ a → flC_P E j V x a → flC_P E j (st_EV (E.Γ j) V) x (2 * a)

theorem flC_EVeq (h : flC_S E j) (V : E.Pot) (x) : (∀ S, S ≠ one → S ≠ two → st_EV (E.Γ j) V x S = V x S) ∧
    st_EV (E.Γ j) V x two = V x two + 6 * (E.Γ j x x : ℂ) * V x four := by
  have hE := flC_envOk h
  obtain ⟨p1, p2, p3, p4, -⟩ := st_2a (flC_env E j) hE
  obtain ⟨-, -, h1, h2⟩ := st_1f (flC_env E j) hE (E.Γ j) p1 p3 V x
  exact ⟨h1, h2⟩
theorem flC_EVlin (h : flC_S E j) (c : ℂ) (V V' : E.Pot) : st_EV (E.Γ j) (c • V + V') = c • st_EV (E.Γ j) V + st_EV (E.Γ j) V' := by
  have hE := flC_envOk h
  obtain ⟨p1, p2, p3, p4, -⟩ := st_2a (flC_env E j) hE
  exact (st_1g (flC_env E j) hE (E.w j) (E.Γ j) p2 p1 c V V' 0).2.2.2.2

theorem flC_2i (P Nc : ℕ) (k₀ : ℝ) : ∃ κs : ℝ, 0 < κs ∧ ∀ κ, κ ≤ κs → ∃ Ls : ℕ, ∀ L, Ls ≤ L → ∀ (l₀ : ℝ≥0) (Cp : ℝ),
    ∃ ρs : ℝ, 0 < ρs ∧ ∀ ρ, ρ ≤ ρs → ∀ E : fl_Par, E.Nc = Nc → E.L = L → E.q = ⟨P, l₀, k₀, κ, ρ⟩ → E.Cp = Cp → ∀ j, flC_S E j → flC_EVb E j := by
  obtain ⟨κs, h1, H⟩ := st_2i st_1a st_1b st_1e st_1j st_3j P Nc k₀
  refine ⟨κs, h1, fun κ hκ => ?_⟩
  obtain ⟨C, -, Ls, H⟩ := H κ hκ
  refine ⟨Ls, fun L hL l₀ Cp => ?_⟩
  obtain ⟨ρs, h2, H⟩ := H L hL l₀ Cp 1
  refine ⟨ρs, h2, fun ρ hρ => ?_⟩
  obtain ⟨es, h3, H⟩ := H ρ hρ
  obtain ⟨gs, h4, H⟩ := H (min es 1) (min_le_left _ _) 1 1
  intro E e1 e2 e3 e4 j h V x a ha hV
  have e0 : 0 < min es 1 := lt_min h3 one_pos
  have g0 : 0 < min gs 1 := lt_min h4 one_pos
  let E' : st_Env := ⟨E.Nc, E.L, E.N, j, E.ne, E.q, E.Cp, 1, min es 1, 1, 1, min gs 1, min gs 1, E.σ, E.aD, E.a, cov_Tj E.L E.σ (j + 1)⟩
  have hE : E'.Ok := ⟨h.Q.hP, h.Q.hNc, h.Q.k0, h.Q.k1, h.Q.κ0, h.sc, h.Q.l0, h.Q.Cp1, le_rfl, h.Q.ρ0, lt_of_le_of_lt h.Q.ρ1 (by norm_num), e0, min_le_right _ _,
    one_pos, le_rfl, g0, min_le_right _ _, by show min gs 1 / 2 ≤ min gs 1; linarith, by show min gs 1 ≤ 2 * min gs 1; linarith⟩
  have H' := (H E' ⟨hE, e3, e1, e2, e4, rfl, rfl, rfl, rfl, min_le_left _ _⟩ false (1 / 2) (Or.inl rfl)).1
  let A : E.Pot := fun _ S => if S = one then 0 else V x S
  have ℓ0 : (0 : ℝ) ≤ E.ℓ j := (E.ℓ j).2
  have hA : st_nV j (E.ℓ j) A ≤ a := stD_nV_le ℓ0 ha fun y S => by
    by_cases hS : S = one
    · simp [A, hS, ha]
    · simpa [A, hS] using hV S hS
  have hEA : st_nV j (E.ℓ j) (st_EV (E.Γ j) A) ≤ 2 * a := by
    have e : st_EV (E.Γ j) A = fun x => st_locx x (st_heat (1 / 2) (E.Γ j) (st_Vx A x)) := by
      funext y; unfold st_EV
      rw [(st_1d E' hE (E.Γ j) (st_2a E' hE).1).1 _ (stF_pol_le (st_1a E' hE A y).1 (by norm_num))]
    rw [e]; exact (H' A).trans (by show 2 * st_nV j (E.ℓ j) A ≤ _; linarith)
  intro S hS
  have e : st_EV (E.Γ j) A x S = st_EV (E.Γ j) V x S := by
    by_cases h2 : S = two
    · rw [h2, (flC_EVeq h A x).2, (flC_EVeq h V x).2]; simp [A]
    · rw [(flC_EVeq h A x).1 S hS h2, (flC_EVeq h V x).1 S hS h2]; simp [A, hS]
  rw [← e]
  exact (stD_coef j ℓ0 _ x S).trans hEA
end Rg
