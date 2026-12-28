import FixedCoupling.RgCrL8
import FixedCoupling.RgCrT19
/-!
# Package C14, part 9: the flows on finite tori, their transport to smaller tori, and continuity of a finite number of steps
-/
open Finset MeasureTheory Filter
open scoped NNReal ContDiff Topology
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Rg
open sY_Idx

section
variable {Nc L N : ℕ} [NeZero L] {q : st_Prm} {Cp CR A C1 C2 M gs c B σ m2 lam C : ℝ} {gb : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} {K : ∀ j, st_Act L N j}

theorem crL_gK (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) : ∀ j, j < N → K j = crL_K Nc L N σ m2 V j := by
  intro j
  induction j with
  | zero => intro _; exact h.flow.K0
  | succ j ih =>
    intro hj
    rw [(h.flow.step hj).1, ih (by omega)]; rfl
theorem crL_gV (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) {j : ℕ} (hj : j + 1 < N) :
    V (j + 1) = crL_vp Nc L N σ m2 j (V j) (crL_K Nc L N σ m2 V j) := by
  rw [← crL_gK h j (by omega)]; exact (h.flow.step hj).2

theorem crL_gD (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) {j : ℕ} (hj : j < N) : crL_Dm L j Cp (gb j) (V j) := by
  have d := (h.K_dom j hj).1
  have e1 : (4 * (crit_V (V j) : st_Pot L N) 0 four).re = (V j).1 := congrArg Prod.fst (ct_crd_V (L := L) (N := N) (V j))
  have e : 2 * (crit_V (V j) : st_Pot L N) 0 two = (((V j).2.2 : ℝ) : ℂ) := by simp only [crit_V]; push_cast; ring
  have a := d.g_lo 0; have b := d.g_hi 0; have n := d.ν 0
  rw [e1] at a b
  rw [e, Complex.norm_real, Real.norm_eq_abs, one_mul] at n
  exact ⟨a, b, (h.z_le j hj).2, n⟩

theorem crL_gle (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) {j : ℕ} (hj : j < N) : gb j ≤ gb 0 := by
  have := (h.near 0 j (by omega)).1; rwa [zero_add] at this

/-- A flow on the torus `N` is a flow on every smaller torus. -/
theorem crL_gT (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (t : crL_Tor L N σ m2) (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (h0 : gb 0 ≤ gs)
    {N' : ℕ} (hN : N' ≤ N) {j : ℕ} (hj : j + 1 < N') : V (j + 1) = crL_vp Nc L N' σ m2 j (V j) (crL_K Nc L N' σ m2 V j) := by
  have cl : ∀ {n : ℕ}, n ≤ N → j < n → ∀ i ≤ j, crE_Kd q (gb i) CR (crL_K Nc L n σ m2 V i) := fun hn hj' =>
    crL_climb X (t.mono hn) hj' (fun i hi => ⟨h.pos i (by omega), (crL_gle h (by omega)).trans h0⟩) (fun i hi => h.ratio i (by omega))
      (fun i hi => crL_gD h (by omega))
  rw [crL_gV h (show j + 1 < N by omega)]
  exact (crL_res X t hN (V := V) (J := j) (by omega) (fun i hi => (cl le_rfl (by omega) i hi).adm) (fun i hi => (cl hN (by omega) i hi).adm) j le_rfl).2 hj

theorem crL_gR (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) (t : crL_Tor L N σ m2) (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) {j : ℕ} (hj : j + 1 < N) :
    gb (j + 1) = gb j - (crit_coef Nc L (j + 2) j σ m2).β * gb j ^ 2 := by
  rw [h.recur j hj, (crL_ceq X t (show j + 2 ≤ N by omega) j (by omega)).1]

/-- Convergence of `β`. -/
theorem crL_bl (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) {s m : ℕ → ℝ} {σ₀ m₀ : ℝ} (N j : ℕ) (h : ∀ n, 0 ≤ s n) (h0 : 0 ≤ σ₀) (hs : Tendsto s atTop (𝓝 σ₀))
    (hm : Tendsto m atTop (𝓝 m₀)) : Tendsto (fun n => (crit_coef Nc L N j (s n) (m n)).β) atTop (𝓝 (crit_coef Nc L N j σ₀ m₀).β) := by
  have w := fun i => crT_w_lim (L := L) (N := N) (Nc := Nc) (j := i) (by have := X.hNc; have := X.hP; omega) h h0 hs hm
  exact (tendsto_finsetSum _ fun x _ => ((w (j + 1) 0 x).pow 2).sub ((w j 0 x).pow 2)).const_mul 9

/-- **Continuity of a finite number of steps.** -/
theorem crL_ct (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c B) {s m : ℕ → ℝ} {σ₀ m₀ : ℝ} {G : ℕ → ℕ → ℝ} {W : ℕ → ℕ → ℝ × ℝ × ℝ} {G₀ : ℕ → ℝ} {W₀ : ℕ → ℝ × ℝ × ℝ} {J : ℕ}
    (hJ : J + 1 < N) (t : ∀ n, crL_Tor L N (s n) (m n)) (t₀ : crL_Tor L N σ₀ m₀) (hs : Tendsto s atTop (𝓝 σ₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (g1 : ∀ n, ∀ j ≤ J, 0 < G n j ∧ G n j ≤ gs) (g2 : ∀ n, ∀ j < J, G n j / 2 ≤ G n (j + 1) ∧ G n (j + 1) ≤ G n j) (d : ∀ n, ∀ j ≤ J, crL_Dm L j Cp (G n j) (W n j))
    (g1' : ∀ j ≤ J, 0 < G₀ j ∧ G₀ j ≤ gs) (g2' : ∀ j < J, G₀ j / 2 ≤ G₀ (j + 1) ∧ G₀ (j + 1) ≤ G₀ j) (d' : ∀ j ≤ J, crL_Dm L j Cp (G₀ j) (W₀ j))
    (hW : ∀ j ≤ J, Tendsto (fun n => W n j) atTop (𝓝 (W₀ j))) : ∀ j ≤ J,
    (∀ Y, Conn (st_G L N j) Y → ∀ φ, Tendsto (fun n => crL_K Nc L N (s n) (m n) (W n) j Y φ) atTop (𝓝 (crL_K Nc L N σ₀ m₀ W₀ j Y φ))) ∧
    Tendsto (fun n => crL_vp Nc L N (s n) (m n) j (W n j) (crL_K Nc L N (s n) (m n) (W n) j)) atTop (𝓝 (crL_vp Nc L N σ₀ m₀ j (W₀ j) (crL_K Nc L N σ₀ m₀ W₀ j))) := by
  have key : ∀ j ≤ J, (∀ Y, Conn (st_G L N j) Y → ∀ φ, Tendsto (fun n => crL_K Nc L N (s n) (m n) (W n) j Y φ) atTop (𝓝 (crL_K Nc L N σ₀ m₀ W₀ j Y φ))) →
      Tendsto (fun n => crL_vp Nc L N (s n) (m n) j (W n j) (crL_K Nc L N (s n) (m n) (W n) j)) atTop (𝓝 (crL_vp Nc L N σ₀ m₀ j (W₀ j) (crL_K Nc L N σ₀ m₀ W₀ j))) ∧
      ∀ Y, Conn (st_G L N (j + 1)) Y → ∀ φ, Tendsto (fun n => crL_K Nc L N (s n) (m n) (W n) (j + 1) Y φ) atTop (𝓝 (crL_K Nc L N σ₀ m₀ W₀ (j + 1) Y φ)) := fun j hj hK => by
    have CR0 := X.CR0.le
    refine X.pt N j s m (fun n => cov_Tj L (s n) (j + 1)) (fun n => G n j) (fun n => W n j) (fun n => crL_K Nc L N (s n) (m n) (W n) j) σ₀ m₀ (cov_Tj L σ₀ (j + 1)) (G₀ j) (W₀ j)
      (crL_K Nc L N σ₀ m₀ W₀ j) (fun n => ?_) ?_ hs hm ?_ (hW j hj) hK
    · obtain ⟨a, b⟩ := g1 n j hj
      have k := crL_climb X (t n) (show j < N by omega) (fun i hi => g1 n i (by omega)) (fun i hi => g2 n i (by omega)) (fun i hi => d n i (by omega)) j le_rfl
      exact ⟨X.sc (t n) (by omega), a, b, (crL_Ad X a (d n j hj) k _ _).mono a.le (by linarith)⟩
    · obtain ⟨a, b⟩ := g1' j hj
      have k := crL_climb X t₀ (show j < N by omega) (fun i hi => g1' i (by omega)) (fun i hi => g2' i (by omega)) (fun i hi => d' i (by omega)) j le_rfl
      exact ⟨X.sc t₀ (by omega), a, b, (crL_Ad X a (d' j hj) k _ _).mono a.le (by linarith)⟩
    · simp only [cov_Tj, Nat.succ_ne_zero, ite_false]
      exact (hs.mul_const _).div_const _
  have kk : ∀ j ≤ J, ∀ Y, Conn (st_G L N j) Y → ∀ φ, Tendsto (fun n => crL_K Nc L N (s n) (m n) (W n) j Y φ) atTop (𝓝 (crL_K Nc L N σ₀ m₀ W₀ j Y φ)) := fun j => by
    induction j with
    | zero => intro _ Y _ φ; exact tendsto_const_nhds
    | succ j ih => intro hj; exact (key j (by omega) (ih (by omega))).2
  exact fun j hj => ⟨kk j hj, (key j hj (kk j hj)).1⟩
end
end Rg
