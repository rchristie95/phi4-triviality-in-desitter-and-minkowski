import RealTime.SoftStatement
/-!
# Calculus on `ℝ⁴`: partial derivatives and the Laplacian
-/
open MeasureTheory Filter Topology
namespace RealTime.AdsM
open RealTime.Soft

/-- `ℝ⁴`. -/
abbrev E4 := Fin 4 → ℝ

/-- The partial derivative. -/
noncomputable def pd (i : Fin 4) (F : E4 → ℝ) (x : E4) : ℝ := fderiv ℝ F x (Pi.single i 1)

lemma upd_eq (x : E4) (i : Fin 4) (s : ℝ) : Function.update x i s = x + (s - x i) • (Pi.single i 1 : E4) := by
  ext j; by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

lemma upd_deriv (x : E4) (i : Fin 4) (s : ℝ) : HasDerivAt (fun s => Function.update x i s) (Pi.single i 1 : E4) s := by
  have h : HasDerivAt (fun s : ℝ => x + (s - x i) • (Pi.single i 1 : E4)) ((1 : ℝ) • (Pi.single i 1 : E4)) s :=
    (((hasDerivAt_id s).sub_const (x i)).smul_const _).const_add x
  rw [one_smul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => upd_eq x i s)

lemma pd_line {F : E4 → ℝ} (h : Differentiable ℝ F) (x : E4) (i : Fin 4) (s : ℝ) : HasDerivAt (fun s => F (Function.update x i s)) (pd i F (Function.update x i s)) s :=
  ((h _).hasFDerivAt.comp_hasDerivAt s (upd_deriv x i s))

lemma pd_smooth {F : E4 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (pd i F) :=
  (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma sm_diff {F : E4 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) : Differentiable ℝ F := h.differentiable (by simp)

/-- The Laplacian in terms of partial derivatives. -/
lemma lap_pd {F : E4 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) (x : E4) : lap F x = ∑ i, pd i (pd i F) x := by
  unfold lap
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have e : deriv (fun s => F (Function.update x i s)) = fun s => pd i F (Function.update x i s) := funext fun s => (pd_line (sm_diff h) x i s).deriv
  rw [e, (pd_line (sm_diff (pd_smooth h i)) x i (x i)).deriv, Function.update_eq_self]

lemma lap_smooth {F : E4 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) (lap F) := by
  rw [funext (lap_pd h)]
  exact ContDiff.sum fun i _ => pd_smooth (pd_smooth h i) i

lemma lap_near {F G : E4 → ℝ} {x : E4} (h : F =ᶠ[𝓝 x] G) : lap F x = lap G x := by
  unfold lap
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Filter.EventuallyEq.iteratedDeriv_eq 2 ?_
  have c : Tendsto (fun s => Function.update x i s) (𝓝 (x i)) (𝓝 x) := by
    have := (upd_deriv x i (x i)).continuousAt.tendsto
    rwa [Function.update_eq_self] at this
  exact c.eventually h

lemma lap_zero (x : E4) : lap (fun _ => (0 : ℝ)) x = 0 := by
  unfold lap; simp

lemma lap_tsupp (F : E4 → ℝ) : tsupport (lap F) ⊆ tsupport F := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport F)
  by_contra k
  exact hx ((lap_near (notMem_tsupport_iff_eventuallyEq.1 k)).trans (lap_zero x))

lemma lap_cpt {F : E4 → ℝ} (h : HasCompactSupport F) : HasCompactSupport (lap F) := h.mono' ((subset_tsupport _).trans (lap_tsupp F))

lemma lap_add {F G : E4 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) (h' : ContDiff ℝ (⊤ : ℕ∞) G) (x : E4) : lap (fun y => F y + G y) x = lap F x + lap G x := by
  have e : ∀ {F G : E4 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G → ∀ i, pd i (fun y => F y + G y) = fun y => pd i F y + pd i G y := fun {F G} h h' i => by
    funext y; unfold pd; rw [fderiv_fun_add (sm_diff h y) (sm_diff h' y)]; rfl
  rw [lap_pd h, lap_pd h', lap_pd (h.add h'), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show pd i (pd i fun y => F y + G y) x = _
  rw [e h h', e (pd_smooth h i) (pd_smooth h' i)]

lemma pd_mul {F G : E4 → ℝ} (h : Differentiable ℝ F) (h' : Differentiable ℝ G) (i : Fin 4) (x : E4) : pd i (fun y => F y * G y) x = F x * pd i G x + G x * pd i F x := by
  unfold pd; rw [fderiv_fun_mul (h x) (h' x)]; simp

/-- `Δ(φ∘F) = φ'(F) ΔF + φ''(F) |∇F|²`. -/
lemma lap_comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {F : E4 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) F) (x : E4) :
    lap (fun y => φ (F y)) x = deriv φ (F x) * lap F x + deriv (deriv φ) (F x) * ∑ i, pd i F x ^ 2 := by
  have sφ : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 hφ).2
  have e : ∀ {ψ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → ∀ i, pd i (fun y => ψ (F y)) = fun y => deriv ψ (F y) * pd i F y := fun {ψ} hψ i => by
    funext y; unfold pd
    have h1 : HasFDerivAt (fun y => ψ (F y)) (deriv ψ (F y) • fderiv ℝ F y) y :=
      ((hψ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt y (sm_diff h y).hasFDerivAt)
    rw [h1.fderiv]; simp
  rw [lap_pd (F := fun y => φ (F y)) (hφ.comp h), lap_pd h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show pd i (pd i fun y => φ (F y)) x = _
  rw [e hφ i, pd_mul (F := fun y => deriv φ (F y)) (sm_diff (sφ.comp h)) (sm_diff (pd_smooth h i)), e sφ i]
  ring

end RealTime.AdsM
