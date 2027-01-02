import RealTime.SoftPf
/-!
# The product `p_i` does not depend on the torus, and it is continuous
-/
open Finset Filter MeasureTheory
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RealTime.Soft.P
open Rg sY_Idx

section
variable {Nc L N N' i : ℕ} [NeZero L] {q : st_Prm} {Cp CR A C1 C2 M gs c BX σ m2 C gt B : ℝ} {G : ℕ → ℝ} {W : ℕ → ℝ × ℝ × ℝ}

/-- The counterterms do not depend on the torus. -/
theorem gW_eq (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c BX) (D : Dt Nc L N i Cp C σ m2 G W) (h0 : G 0 ≤ gs) (h : N' ≤ N) (hJ : i + 2 ≤ N') {j : ℕ} (hj : j ≤ i) :
    gW Nc L N σ m2 W j = gW Nc L N' σ m2 W j := by
  have D' := D.res X h0 h hJ
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := X.hL; omega)
  have ag := (crL_res X D.t h (V := W) (J := i) (by omega) (fun i hi => (D.kd X h0 i hi).adm) (fun i hi => (D'.kd X h0 i hi).adm) j hj).1
  obtain ⟨r0, r1⟩ := crL_rg X (show 1 ≤ N' - (j + 1) by omega)
  rw [show N' - (j + 1) + 1 = N' - j by omega] at r1
  exact (tr_step X.hP X.hNc (X.sc D.t (by omega)) (X.sc D'.t (by omega)) (V := crit_V (W j)) (V' := crit_V (W j)) (fun _ => rfl) (D.kd X h0 j hj).adm
    (D'.kd X h0 j hj).adm r0 r1 (by rw [sub_add_cancel]; exact pow_le_pow_right₀ hL (by omega)) (by rw [sub_add_cancel]) ag).1

/-- **The perturbed flow on two tori.** -/
theorem fW_tr (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c BX) (D : Dt Nc L N i Cp C σ m2 G W) (h0 : G 0 ≤ gs) (h : N' ≤ N) (hJ : i + 2 ≤ N') {τ : ℝ}
    (a : ∀ j ≤ i, st_Adm (fW Nc L N q Cp σ m2 W i τ j).2) (a' : ∀ j ≤ i, st_Adm (fW Nc L N' q Cp σ m2 W i τ j).2) : ∀ j ≤ i,
    crT_P (fW Nc L N q Cp σ m2 W i τ j).1 (fW Nc L N' q Cp σ m2 W i τ j).1 ∧
    ct_Agr L j N N' ((L : ℤ) ^ (N' - j) - 40) (fW Nc L N q Cp σ m2 W i τ j).2 (fW Nc L N' q Cp σ m2 W i τ j).2 := fun j => by
  have D' := D.res X h0 h hJ
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := X.hL; omega)
  induction j with
  | zero => intro _; exact ⟨fun x => rfl, fun Y _ _ _ φ φ' _ => rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨e, ag⟩ := ih (by omega)
    obtain ⟨r0, r1⟩ := crL_rg X (show 1 ≤ N' - (j + 1) by omega)
    rw [show N' - (j + 1) + 1 = N' - j by omega] at r1
    have T := (tr_step X.hP X.hNc (X.sc D.t (by omega)) (X.sc D'.t (by omega)) e (a j (by omega)) (a' j (by omega)) r0 r1
      (by rw [sub_add_cancel]; exact pow_le_pow_right₀ hL (by omega)) (by rw [sub_add_cancel]) ag).2 (gW Nc L N σ m2 W j)
    rw [fW_succ, fW_succ, ← gW_eq X D h0 h hJ (show j ≤ i by omega)]
    exact T

/-- A number that is `O(τ²)/τ` for all small `τ` is zero. -/
theorem zero_of {x a τ0 : ℝ} (ha : 0 ≤ a) (h0 : 0 < τ0) (h : ∀ τ, 0 < τ → τ ≤ τ0 → |x| * τ ≤ a * τ ^ 2) : x = 0 := by
  by_contra hx
  have hx : 0 < |x| := abs_pos.2 hx
  have b : 0 < a + 1 := by linarith
  have t := h (min τ0 (|x| / (2 * (a + 1)))) (by positivity) (min_le_left _ _)
  set τ := min τ0 (|x| / (2 * (a + 1)))
  have tp : 0 < τ := by positivity
  have t2 : τ * (2 * (a + 1)) ≤ |x| := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith

/-- **`p_i` does not depend on the torus.** -/
theorem pW_eq (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c BX) (H : Der Nc L q Cp CR C gt B) (D : Dt Nc L N i Cp C σ m2 G W) (h0 : G 0 ≤ gs) (h0' : G 0 ≤ gt)
    (h : N' ≤ N) (hJ : i + 2 ≤ N') : pW Nc L N q Cp σ m2 W i = pW Nc L N' q Cp σ m2 W i := by
  have D' := D.res X h0 h hJ
  obtain ⟨τ0, C', t0, hC', H⟩ := H i (G i) (D.pos i le_rfl)
  refine sub_eq_zero.1 (zero_of (a := 2 * C') (by positivity) t0 fun τ h1 h2 => ?_)
  obtain ⟨a1, a2⟩ := H N σ m2 G W D h0' le_rfl τ h1 h2
  obtain ⟨b1, b2⟩ := H N' σ m2 G W D' h0' le_rfl τ h1 h2
  have e : (fW Nc L N q Cp σ m2 W i τ i).1 0 = (fW Nc L N' q Cp σ m2 W i τ i).1 0 := by
    have := (fW_tr X D h0 h hJ (fun j hj => (a2 j hj).2.1) (fun j hj => (b2 j hj).2.1) i le_rfl).1 0
    have z : ∀ n, crT_p n 0 = 0 := fun n => by funext i; simp [crT_p]
    rwa [z, z] at this
  have e' : (crit_V (W i) : st_Pot L N) 0 two = (crit_V (W i) : st_Pot L N') 0 two := rfl
  rw [e, e'] at a1
  rw [← abs_of_pos h1, ← abs_mul, abs_of_pos h1]
  calc _ = ‖(((pW Nc L N q Cp σ m2 W i - pW Nc L N' q Cp σ m2 W i) * τ : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(2 * ((fW Nc L N' q Cp σ m2 W i τ i).1 0 two - (crit_V (W i) : st_Pot L N') 0 two) - ((pW Nc L N' q Cp σ m2 W i * τ : ℝ) : ℂ)) -
        (2 * ((fW Nc L N' q Cp σ m2 W i τ i).1 0 two - (crit_V (W i) : st_Pot L N') 0 two) - ((pW Nc L N q Cp σ m2 W i * τ : ℝ) : ℂ))‖ := by
      congr 1; push_cast; ring
    _ ≤ C' * τ ^ 2 + C' * τ ^ 2 := (norm_sub_le _ _).trans (add_le_add b1 a1)
    _ = _ := by ring

/-- **Continuity of the perturbed flow** on a fixed torus. -/
theorem fW_lim (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c BX) (St : StepC Nc L q Cp CR gt B) {s m : ℕ → ℝ} {σ₀ m₀ : ℝ} {G : ℕ → ℕ → ℝ} {W : ℕ → ℕ → ℝ × ℝ × ℝ}
    {G₀ : ℕ → ℝ} {W₀ : ℕ → ℝ × ℝ × ℝ} (D : ∀ n, Dt Nc L N i Cp C (s n) (m n) (G n) (W n)) (D₀ : Dt Nc L N i Cp C σ₀ m₀ G₀ W₀)
    (h0 : ∀ n, G n 0 ≤ gs) (h0' : ∀ n, G n 0 ≤ gt) (h1 : G₀ 0 ≤ gs) (h1' : G₀ 0 ≤ gt) (hs : Tendsto s atTop (𝓝 σ₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hW : ∀ j ≤ i, Tendsto (fun n => W n j) atTop (𝓝 (W₀ j))) {τ : ℝ}
    (a : ∀ n, ∀ j ≤ i, st_DB j (G n j) B Cp (fW Nc L N q Cp (s n) (m n) (W n) i τ j).1 ∧ st_Adm (fW Nc L N q Cp (s n) (m n) (W n) i τ j).2 ∧
      st_nK q 1 (G n j) (fW Nc L N q Cp (s n) (m n) (W n) i τ j).2 ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * G n j ^ 3))
    (a₀ : ∀ j ≤ i, st_DB j (G₀ j) B Cp (fW Nc L N q Cp σ₀ m₀ W₀ i τ j).1 ∧ st_Adm (fW Nc L N q Cp σ₀ m₀ W₀ i τ j).2 ∧
      st_nK q 1 (G₀ j) (fW Nc L N q Cp σ₀ m₀ W₀ i τ j).2 ≤ ENNReal.ofReal (CR * (1 + B) ^ 3 * G₀ j ^ 3)) : ∀ j ≤ i,
    crT_PC (fun n => (fW Nc L N q Cp (s n) (m n) (W n) i τ j).1) (fW Nc L N q Cp σ₀ m₀ W₀ i τ j).1 ∧
    ∀ Y, Conn (st_G L N j) Y → ∀ φ, Tendsto (fun n => (fW Nc L N q Cp (s n) (m n) (W n) i τ j).2 Y φ) atTop (𝓝 ((fW Nc L N q Cp σ₀ m₀ W₀ i τ j).2 Y φ)) := fun j => by
  have hN := D₀.hJ
  have CR0 := X.CR0
  have KK := crL_ct X (N := N) (J := i) (by omega) (fun n => (D n).t) D₀.t hs hm (fun n j hj => ⟨(D n).pos j hj, ((D n).le0 hj).trans (h0 n)⟩) (fun n => (D n).ra)
    (fun n => (D n).dm) (fun j hj => ⟨D₀.pos j hj, (D₀.le0 hj).trans h1⟩) D₀.ra D₀.dm hW
  have ad : ∀ {σ m2 G W}, Dt Nc L N i Cp C σ m2 G W → G 0 ≤ gs → ∀ j ≤ i,
      crit_Ad q (G j) Cp (8 * CR) (crit_w Nc L N j σ m2) (crit_G Nc L N j σ m2) (W j) (crL_K Nc L N σ m2 W j) := fun D h j hj =>
    (crL_Ad X (D.pos j hj) (D.dm j hj) (D.kd X h j hj) _ _).mono (D.pos j hj).le (by linarith)
  induction j with
  | zero =>
    intro _
    refine ⟨fun x S => ?_, fun Y _ φ => tendsto_const_nhds⟩
    exact (crT_V_lim (hW 0 (Nat.zero_le _)) x S).add tendsto_const_nhds
  | succ j ih =>
    intro hj
    obtain ⟨e1, e2⟩ := ih (by omega)
    have hT : Tendsto (fun n => cov_Tj L (s n) (j + 1)) atTop (𝓝 (cov_Tj L σ₀ (j + 1))) := by
      simp only [cov_Tj, Nat.succ_ne_zero, ite_false]
      exact (hs.mul_const _).div_const _
    have R := St N j s m (fun n => cov_Tj L (s n) (j + 1)) (fun n => G n j) (fun n => W n j) (fun n => crL_K Nc L N (s n) (m n) (W n) j)
      (fun n => (fW Nc L N q Cp (s n) (m n) (W n) i τ j).1) (fun n => (fW Nc L N q Cp (s n) (m n) (W n) i τ j).2) σ₀ m₀ (cov_Tj L σ₀ (j + 1)) (G₀ j) (W₀ j)
      (crL_K Nc L N σ₀ m₀ W₀ j) (fW Nc L N q Cp σ₀ m₀ W₀ i τ j).1 (fW Nc L N q Cp σ₀ m₀ W₀ i τ j).2
      (fun n => ⟨X.sc (D n).t (by omega), (D n).pos j (by omega), ((D n).le0 (by omega)).trans (h0' n), ad (D n) (h0 n) j (by omega), (a n j (by omega)).1,
        (a n j (by omega)).2.1, (a n j (by omega)).2.2⟩)
      ⟨X.sc D₀.t (by omega), D₀.pos j (by omega), (D₀.le0 (by omega)).trans h1', ad D₀ h1 j (by omega), (a₀ j (by omega)).1, (a₀ j (by omega)).2.1, (a₀ j (by omega)).2.2⟩
      hs hm hT (hW j (by omega)) (KK j (by omega)).1 e1 e2
    exact R

/-- **Continuity of `p_i`** on a fixed torus. -/
theorem pW_lim (X : crL_Ctx Nc L q Cp CR A C1 C2 M gs c BX) (St : StepC Nc L q Cp CR gt B) (H : Der Nc L q Cp CR C gt B) {s m : ℕ → ℝ} {σ₀ m₀ g0 : ℝ}
    {G : ℕ → ℕ → ℝ} {W : ℕ → ℕ → ℝ × ℝ × ℝ}
    {G₀ : ℕ → ℝ} {W₀ : ℕ → ℝ × ℝ × ℝ} (D : ∀ n, Dt Nc L N i Cp C (s n) (m n) (G n) (W n)) (D₀ : Dt Nc L N i Cp C σ₀ m₀ G₀ W₀)
    (h0 : ∀ n, G n 0 ≤ gs) (h0' : ∀ n, G n 0 ≤ gt) (h1 : G₀ 0 ≤ gs) (h1' : G₀ 0 ≤ gt) (hs : Tendsto s atTop (𝓝 σ₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hW : ∀ j ≤ i, Tendsto (fun n => W n j) atTop (𝓝 (W₀ j))) (g00 : 0 < g0) (hg : ∀ n, g0 ≤ G n i) (hg' : g0 ≤ G₀ i) :
    Tendsto (fun n => pW Nc L N q Cp (s n) (m n) (W n) i) atTop (𝓝 (pW Nc L N q Cp σ₀ m₀ W₀ i)) := by
  obtain ⟨τ0, C', t0, hC', H⟩ := H i g0 g00
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨τ, tp, t1, t2⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ0 ∧ 4 * (C' * τ) ≤ ε :=
    ⟨min τ0 (ε / (4 * (C' + 1))), by positivity, min_le_left _ _, by
      have h : min τ0 (ε / (4 * (C' + 1))) * (4 * (C' + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      have : 0 < min τ0 (ε / (4 * (C' + 1))) := by positivity
      nlinarith⟩
  have H1 := fun n => H N _ _ _ _ (D n) (h0' n) (hg n) τ tp t1
  have H0 := H N _ _ _ _ D₀ h1' hg' τ tp t1
  have F := ((fW_lim X St D D₀ h0 h0' h1 h1' hs hm hW (fun n => (H1 n).2) H0.2 i le_rfl).1 0 two).sub (crT_V_lim (L := L) (N := N) (hW i le_rfl) 0 two)
  obtain ⟨n0, hn⟩ := Metric.tendsto_atTop.1 (F.const_mul 2) (ε * τ / 2) (by positivity)
  refine ⟨n0, fun n hnn => ?_⟩
  have f := hn n hnn
  rw [dist_eq_norm] at f
  have e := (H1 n).1
  have e0 := H0.1
  set x := pW Nc L N q Cp (s n) (m n) (W n) i
  set y := pW Nc L N q Cp σ₀ m₀ W₀ i
  set u := 2 * ((fW Nc L N q Cp (s n) (m n) (W n) i τ i).1 0 two - (crit_V (W n i) : st_Pot L N) 0 two)
  set v := 2 * ((fW Nc L N q Cp σ₀ m₀ W₀ i τ i).1 0 two - (crit_V (W₀ i) : st_Pot L N) 0 two)
  have : |x - y| * τ < ε * τ := by
    calc _ = ‖(((x - y) * τ : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos tp]
      _ = ‖(u - v) - (u - ((x * τ : ℝ) : ℂ)) + (v - ((y * τ : ℝ) : ℂ))‖ := by congr 1; push_cast; ring
      _ ≤ ‖u - v‖ + ‖u - ((x * τ : ℝ) : ℂ)‖ + ‖v - ((y * τ : ℝ) : ℂ)‖ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ < ε * τ / 2 + C' * τ ^ 2 + C' * τ ^ 2 := by linarith
      _ ≤ _ := by nlinarith
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_right this tp.le
end
end RealTime.Soft.P
