import FixedCoupling.RgFlDef
/-!
# Package F2, part 1: the derivative of one step is linear, and its norm on activities

* `flB_D F V K v k`: the derivative of `F` at `(V,K)` in the direction `(v,k)`, the sum of the two `st_der` in `fl_Par.dstep`.
* `flB_dir`, `flB_lin`, `flB_D_split`: it is the derivative along the complex line, and complex linear in `(v,k)`.
* `flB_An_K`: clause `bdD` of `st_Concl` gives the analyticity that is used, for directions of any finite size.
* `flB_DK`: `D K₊[v,k]` is an activity, with `‖D K₊[v,k]‖ ≤ (1/32) L^{-1/2} ‖k‖ + M_{1,0} (1+B)³ g² ‖v‖`.
-/
open Finset MeasureTheory
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg

section abs
variable {L N j : ℕ} [NeZero L] {F : st_Pot L N → st_Act L N j → ℂ} {V : st_Pot L N} {K : st_Act L N j} {P : st_Act L N j → Prop}

/-- The derivative in the direction `(v,k)`. -/
noncomputable def flB_D (F : st_Pot L N → st_Act L N j → ℂ) (V : st_Pot L N) (K : st_Act L N j) (v : st_Pot L N) (k : st_Act L N j) : ℂ :=
  st_der (m := 1) (n := 0) F V K (fun _ => v) (fun _ => 0) + st_der (m := 0) (n := 1) F V K (fun _ => 0) (fun _ => k)
/-- `F` is analytic along all affine families whose directions of activities satisfy `P`. -/
def flB_An (P : st_Act L N j → Prop) (F : st_Pot L N → st_Act L N j → ℂ) (V : st_Pot L N) (K : st_Act L N j) : Prop :=
  ∀ (m n : ℕ) (dV : Fin m → st_Pot L N) (dK : Fin n → st_Act L N j), (∀ i, P (dK i)) → AnalyticAt ℂ (st_line F V K dV dK) 0

theorem flB_dir (h : flB_An P F V K) {v : st_Pot L N} {k : st_Act L N j} (hk : P k) :
    HasDerivAt (fun t : ℂ => F (V + t • v) (K + t • k)) (flB_D F V K v k) 0 := by
  have h1 := (h 1 1 (fun _ => v) (fun _ => k) fun _ => hk).differentiableAt
  have a := stH_ln h1 (Pi.single (.inl 0) 1 + Pi.single (.inr 0) 1)
  have e1 := (stH_ln h1 (Pi.single (.inl 0) 1)).deriv
  have e2 := (stH_ln h1 (Pi.single (.inr 0) 1)).deriv
  have f1 : (fun w : ℂ => st_line F V K (fun _ : Fin 1 => v) (fun _ : Fin 1 => k) (0 + w • Pi.single (.inl 0) 1)) = fun w : ℂ => F (V + w • v) K := by
    funext w; simp [st_line, zero_add]
  have f2 : (fun w : ℂ => st_line F V K (fun _ : Fin 1 => v) (fun _ : Fin 1 => k) (0 + w • Pi.single (.inr 0) 1)) = fun w : ℂ => F V (K + w • k) := by
    funext w; simp [st_line, zero_add]
  have f3 : (fun w : ℂ => st_line F V K (fun _ : Fin 1 => v) (fun _ : Fin 1 => k) (0 + w • (Pi.single (.inl 0) 1 + Pi.single (.inr 0) 1))) =
      fun w : ℂ => F (V + w • v) (K + w • k) := by
    funext w; simp [st_line, zero_add]
  rw [f1] at e1; rw [f2] at e2
  rw [f3, map_add, ← e1, ← e2] at a
  unfold flB_D
  rw [stH_der10 (h 1 0 _ _ fun i => i.elim0), stH_der01 (h 0 1 _ _ fun _ => hk)]
  exact a

theorem flB_lin (h : flB_An P F V K) {v v' : st_Pot L N} {k k' : st_Act L N j} (hk : P k) (hk' : P k') (a : ℂ) (ha : P (a • k + k')) :
    flB_D F V K (a • v + v') (a • k + k') = a * flB_D F V K v k + flB_D F V K v' k' := by
  have h1 := (h 2 2 ![v, v'] ![k, k'] fun i => by fin_cases i <;> [exact hk; exact hk']).differentiableAt
  set l := fderiv ℂ (st_line F V K ![v, v'] ![k, k']) 0
  have key : ∀ c d : ℂ, P (c • k + d • k') → flB_D F V K (c • v + d • v') (c • k + d • k') =
      c * l (Pi.single (.inl 0) 1 + Pi.single (.inr 0) 1) + d * l (Pi.single (.inl 1) 1 + Pi.single (.inr 1) 1) := fun c d hP => by
    have e := stH_ln h1 (c • (Pi.single (.inl 0) 1 + Pi.single (.inr 0) 1) + d • (Pi.single (.inl 1) 1 + Pi.single (.inr 1) 1))
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
    refine (flB_dir h hP).unique (e.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    simp only [st_line, Fin.sum_univ_two, zero_add]
    congr 1
    · simp [smul_add, smul_smul]
    · simp [smul_add, smul_smul]
  have k1 := key 1 0 (by simpa using hk)
  have k2 := key 0 1 (by simpa using hk')
  have k3 := key a 1 (by simpa using ha)
  simp only [one_smul, zero_smul, add_zero, zero_add, one_mul, zero_mul] at k1 k2 k3
  rw [k3, k1, k2]

theorem flB_D_zero (h : flB_An P F V K) (h0 : P 0) : flB_D F V K 0 0 = 0 := by
  have := flB_lin h (v := 0) (v' := 0) h0 h0 1 (by simpa using h0)
  simp only [one_smul, add_zero, one_mul] at this
  linear_combination -this
theorem flB_D_smul (h : flB_An P F V K) (h0 : P 0) {k : st_Act L N j} (hk : P k) (c : ℂ) (hc : P (c • k)) (v : st_Pot L N) :
    flB_D F V K (c • v) (c • k) = c * flB_D F V K v k := by
  have := flB_lin h (v := v) (v' := 0) hk h0 c (by simpa using hc)
  simpa [flB_D_zero h h0] using this
theorem flB_D_split (h : flB_An P F V K) (h0 : P 0) {k : st_Act L N j} (hk : P k) (v : st_Pot L N) :
    flB_D F V K v k = flB_D F V K v 0 + flB_D F V K 0 k := by
  have := flB_lin h (v := v) (v' := 0) h0 hk 1 (by simpa using hk)
  simpa using this
theorem flB_D_v (h : flB_An P F V K) (h0 : P 0) (v : st_Pot L N) :
    flB_D F V K v 0 = st_der (m := 1) (n := 0) F V K (fun _ => v) (fun _ => 0) := by
  unfold flB_D
  rw [stH_der01 (dV := fun _ : Fin 0 => 0) (dK := fun _ : Fin 1 => 0) (h 0 1 _ _ fun _ => h0)]
  simp
theorem flB_D_k (h : flB_An P F V K) (k : st_Act L N j) :
    flB_D F V K 0 k = st_der (m := 0) (n := 1) F V K (fun _ => 0) (fun _ => k) := by
  unfold flB_D
  rw [stH_der10 (dV := fun _ : Fin 1 => 0) (dK := fun _ : Fin 0 => 0) (h 1 0 _ _ fun i => i.elim0)]
  simp
end abs

section act
variable {L N j : ℕ} [NeZero L] {q : st_Prm}

theorem flB_nK_congr {K K' : st_Act L N j} (h : ∀ X, Conn (st_G L N j) X → K X = K' X) (a g : ℝ) : st_nK q a g K = st_nK q a g K' := by
  have e1 : st_nl q a K = st_nl q a K' := iSup_congr fun X => iSup_congr fun hX => by rw [h X hX]
  have e2 : st_nh q a g K = st_nh q a g K' := iSup_congr fun X => iSup_congr fun hX => by rw [h X hX]
  rw [st_nK, st_nK, e1, e2]
theorem flB_nK_scale (hρ : 0 < q.ρ) {a g : ℝ} {K : st_Act L N j} (hK : st_Adm K) {l : ℝ} (hl : 0 < l) (h : st_nK q a g K ≤ ENNReal.ofReal l) :
    st_nK q a g (((l⁻¹ : ℝ) : ℂ) • K) ≤ 1 := by
  refine (stH_nK_smul hρ _ hK).trans ((mul_le_mul_right h _).trans ?_)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one]
theorem flB_nV_scale {i : ℕ} {h : ℝ} {v : st_Pot L N} {l : ℝ} (hl : 0 < l) (hv : st_nV i h v ≤ l) : st_nV i h (((l⁻¹ : ℝ) : ℂ) • v) ≤ 1 := by
  rw [stD_nV_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hl, mul_one]; exact hv
theorem flB_lim {X : ℝ≥0∞} {n m : ℝ} (h : ∀ c > n, X ≤ ENNReal.ofReal (c * m)) : X ≤ ENNReal.ofReal (n * m) := by
  have hc : Continuous fun c : ℝ => ENNReal.ofReal (c * m) := ENNReal.continuous_ofReal.comp (continuous_id.mul continuous_const)
  exact ge_of_tendsto ((hc.tendsto n).mono_left (nhdsWithin_le_nhds (s := Set.Ioi n))) (Filter.eventually_of_mem self_mem_nhdsWithin fun c hc => h c hc)

/-- The directions of activities: finite norm. -/
def flB_P (q : st_Prm) (g : ℝ) (k : st_Act L N j) : Prop := st_Adm k ∧ st_nK q 1 g k ≠ ⊤
theorem flB_P_zero (q : st_Prm) (g : ℝ) : flB_P q g (0 : st_Act L N j) := by
  refine ⟨stH_adm_zero, ?_⟩
  have h : ∀ (p : Seminorm ℝ (st_Fld L N)) φ, norm_T p (0 : st_Fn L N) φ = 0 := fun p φ => (norm_T_const p (0 : ℂ) φ).trans (by simp)
  simp [st_nK, st_nl, st_nh, h]
theorem flB_P_comb (hρ : 0 < q.ρ) {g : ℝ} {k k' : st_Act L N j} (h : flB_P q g k) (h' : flB_P q g k') (a : ℂ) : flB_P q g (a • k + k') := by
  have ha := stH_adm_smul a h.1
  refine ⟨stH_adm_add ha h'.1, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) h.2, h'.2⟩)
    ((stH_nK_add hρ ha h'.1).trans (add_le_add (stH_nK_smul hρ a h.1) le_rfl))⟩
theorem flB_P_smul (hρ : 0 < q.ρ) {g : ℝ} {k : st_Act L N j} (h : flB_P q g k) (a : ℂ) : flB_P q g (a • k) := by
  simpa using flB_P_comb hρ h (flB_P_zero q g) a

variable {g gp B Cp CL CR CB : ℝ} {Mc : ℕ → ℕ → ℝ} {w Γ : st_Cov L N} {γ : ℂ} {Vb V : st_Pot L N} {Kb K : st_Act L N j}

theorem flB_An_K (hρ : 0 < q.ρ) (hc : st_Concl q g gp B Cp CL CR CB Mc w Γ γ Vb Kb V K) {X} (hX : Conn (st_G L N (j + 1)) X) (φ : st_Fld L N) :
    flB_An (flB_P q g) (fun V K => st_oK w Γ γ V K X φ) V K := fun m n dV dK hd => by
  let a : Fin m → ℝ := fun i => st_nV j (mom_l q.l₀ L j) (dV i) + 1
  let b : Fin n → ℝ := fun i => (st_nK q 1 g (dK i)).toReal + 1
  have a0 : ∀ i, 0 < a i := fun i => by have := stD_nV_nonneg j (mom_l q.l₀ L j) (dV i); positivity
  have b0 : ∀ i, 0 < b i := fun i => by have := ENNReal.toReal_nonneg (a := st_nK q 1 g (dK i)); positivity
  have h := (hc.bdD m n (fun i => (((a i)⁻¹ : ℝ) : ℂ) • dV i) (fun i => (((b i)⁻¹ : ℝ) : ℂ) • dK i)
    (fun i => flB_nV_scale (a0 i) (by simp [a])) (fun i => stH_adm_smul _ (hd i).1) (fun i => flB_nK_scale hρ (hd i).1 (b0 i)
      ((ENNReal.ofReal_toReal (hd i).2).ge.trans (ENNReal.ofReal_le_ofReal (by simp [b]))))).1 X hX φ
  let T : (Fin m ⊕ Fin n → ℂ) → (Fin m ⊕ Fin n → ℂ) := fun z s => ((Sum.elim a b s : ℝ) : ℂ) * z s
  have hT : AnalyticAt ℂ T 0 := by
    refine AnalyticAt.pi fun s => ?_
    exact analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ⊕ Fin n => ℂ) s).analyticAt 0)
  have e : st_line (fun V K => st_oK w Γ γ V K X φ) V K dV dK = st_line (fun V K => st_oK w Γ γ V K X φ) V K
      (fun i => (((a i)⁻¹ : ℝ) : ℂ) • dV i) (fun i => (((b i)⁻¹ : ℝ) : ℂ) • dK i) ∘ T := by
    funext z
    have e1 : ∑ i, T z (.inl i) • (((a i)⁻¹ : ℝ) : ℂ) • dV i = ∑ i, z (.inl i) • dV i := sum_congr rfl fun i _ => by
      rw [smul_smul]; congr 1; simp only [T, Sum.elim_inl]
      have : (a i : ℂ) ≠ 0 := by exact_mod_cast (a0 i).ne'
      push_cast; field_simp
    have e2 : ∑ i, T z (.inr i) • (((b i)⁻¹ : ℝ) : ℂ) • dK i = ∑ i, z (.inr i) • dK i := sum_congr rfl fun i _ => by
      rw [smul_smul]; congr 1; simp only [T, Sum.elim_inr]
      have : (b i : ℂ) ≠ 0 := by exact_mod_cast (b0 i).ne'
      push_cast; field_simp
    simp only [st_line, Function.comp_apply]
    rw [e1, e2]
  rw [e]
  exact h.comp_of_eq hT (by funext s; simp [T])

/-- **F2.2 for activities.** -/
theorem flB_DK (hρ : 0 < q.ρ) (hc : st_Concl q g gp B Cp CL CR CB Mc w Γ γ Vb Kb V K) (v : st_Pot L N) {k : st_Act L N j} (hk : flB_P q g k) :
    st_Adm (fun X φ => flB_D (fun V K => st_oK w Γ γ V K X φ) V K v k) ∧
    st_nK q 1 gp (fun X φ => flB_D (fun V K => st_oK w Γ γ V K X φ) V K v k) ≤ ENNReal.ofReal (1 / 32 * (L : ℝ) ^ (-1 / 2 : ℝ)) * st_nK q 1 g k +
      ENNReal.ofReal (st_nV j (mom_l q.l₀ L j) v * (Mc 1 0 * (1 + B) ^ 3 * g ^ 2)) := by
  have an := fun {X} (hX : Conn (st_G L N (j + 1)) X) φ => flB_An_K hρ hc hX φ
  have p0 := flB_P_zero (L := L) (N := N) (j := j) q g
  set A₁ : st_Act L N (j + 1) := fun X φ => flB_D (fun V K => st_oK w Γ γ V K X φ) V K v 0
  set A₂ : st_Act L N (j + 1) := fun X φ => flB_D (fun V K => st_oK w Γ γ V K X φ) V K 0 k
  have e0 : ∀ X, Conn (st_G L N (j + 1)) X → (fun φ => flB_D (fun V K => st_oK w Γ γ V K X φ) V K v k) = (A₁ + A₂) X := fun X hX =>
    funext fun φ => flB_D_split (an hX φ) p0 hk v
  -- potentials
  have h1 : ∀ c > st_nV j (mom_l q.l₀ L j) v, st_Adm A₁ ∧ st_nK q 1 gp A₁ ≤ ENNReal.ofReal (c * (Mc 1 0 * (1 + B) ^ 3 * g ^ 2)) := fun c hcc => by
    have c0 : 0 < c := (stD_nV_nonneg _ _ _).trans_lt hcc
    obtain ⟨-, u1, u2⟩ := hc.bdD 1 0 (fun _ => ((c⁻¹ : ℝ) : ℂ) • v) (fun _ => 0) (fun _ => flB_nV_scale c0 hcc.le) (fun i => i.elim0) (fun i => i.elim0)
    rw [ite_eq_left rfl, show (3 - ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at u2
    have e : ∀ X, Conn (st_G L N (j + 1)) X → A₁ X = ((c : ℂ) • fun X φ => st_der (m := 1) (n := 0) (fun V K => st_oK w Γ γ V K X φ) V K
        (fun _ => ((c⁻¹ : ℝ) : ℂ) • v) (fun _ => 0)) X := fun X hX => funext fun φ => by
      have a1 := flB_D_smul (an hX φ) p0 p0 (c : ℂ) (by simpa using p0) (((c⁻¹ : ℝ) : ℂ) • v)
      rw [stH_unscale c0.ne', smul_zero, flB_D_v (an hX φ) p0 (((c⁻¹ : ℝ) : ℂ) • v)] at a1
      exact a1
    refine ⟨stH_adm_congr e (stH_adm_smul _ u1), ?_⟩
    rw [flB_nK_congr e]
    refine (stH_nK_smul hρ _ u1).trans ((mul_le_mul_right u2 _).trans_eq ?_)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg c0.le, ← ENNReal.ofReal_mul c0.le]
  -- activities
  have h2 : ∀ c > (st_nK q 1 g k).toReal, st_Adm A₂ ∧ st_nK q 1 gp A₂ ≤ ENNReal.ofReal (c * (1 / 32 * (L : ℝ) ^ (-1 / 2 : ℝ))) := fun c hcc => by
    have c0 : 0 < c := ENNReal.toReal_nonneg.trans_lt hcc
    have hn := flB_nK_scale hρ hk.1 c0 ((ENNReal.ofReal_toReal hk.2).ge.trans (ENNReal.ofReal_le_ofReal hcc.le))
    have ha := stH_adm_smul ((c⁻¹ : ℝ) : ℂ) hk.1
    have u2 := hc.contr _ ha hn
    have u1 := (hc.bdD 0 1 (fun _ => 0) (fun _ => ((c⁻¹ : ℝ) : ℂ) • k) (fun i => i.elim0) (fun _ => ha) (fun _ => hn)).2.1
    have e : ∀ X, Conn (st_G L N (j + 1)) X → A₂ X = ((c : ℂ) • fun X φ => st_der (m := 0) (n := 1) (fun V K => st_oK w Γ γ V K X φ) V K
        (fun _ => 0) (fun _ => ((c⁻¹ : ℝ) : ℂ) • k)) X := fun X hX => funext fun φ => by
      have a1 := flB_D_smul (an hX φ) p0 (flB_P_smul hρ hk _) (c : ℂ) (by rw [stH_unscale c0.ne']; exact hk) 0
      rw [stH_unscale c0.ne', smul_zero, flB_D_k (an hX φ) (((c⁻¹ : ℝ) : ℂ) • k)] at a1
      exact a1
    refine ⟨stH_adm_congr e (stH_adm_smul _ u1), ?_⟩
    rw [flB_nK_congr e]
    refine (stH_nK_smul hρ _ u1).trans ((mul_le_mul_right u2 _).trans_eq ?_)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg c0.le, ← ENNReal.ofReal_mul c0.le]
  have a1 := (h1 _ (lt_add_one _)).1
  have a2 := (h2 _ (lt_add_one _)).1
  refine ⟨stH_adm_congr e0 (stH_adm_add a1 a2), ?_⟩
  rw [flB_nK_congr e0]
  refine (stH_nK_add hρ a1 a2).trans ((add_le_add (flB_lim fun c hc => (h1 c hc).2) (flB_lim fun c hc => (h2 c hc).2)).trans_eq ?_)
  rw [add_comm, mul_comm (st_nK q 1 g k).toReal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hk.2]
end act
end Rg
