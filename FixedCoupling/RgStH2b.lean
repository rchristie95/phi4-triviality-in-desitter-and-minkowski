import FixedCoupling.RgStH2
/-!
# Package 8, file 2b: families analytic in parameters, smooth in the field, with all derivatives analytic
`stH_An O φ₀ m G`: for `z ∈ O` the function `G z` is smooth at `φ₀`, and its derivatives at `φ₀` of order `≤ m` are analytic in `z`.
Closed under sums, products, exponential, inverse. `stH_An_iff`: the same as analyticity of `iteratedFDeriv ℝ k (G z) φ₀ f`, `k ≤ m`.
-/
open Finset
open scoped NNReal ContDiff Topology
set_option linter.unusedSectionVars false
namespace Rg
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {O : Set (Fin n → ℂ)} {φ₀ : E}

def stH_An (O : Set (Fin n → ℂ)) (φ₀ : E) : ℕ → ((Fin n → ℂ) → E → ℂ) → Prop
  | 0, G => (∀ z ∈ O, ContDiffAt ℝ ∞ (G z) φ₀) ∧ AnalyticOnNhd ℂ (fun z => G z φ₀) O
  | m + 1, G => ((∀ z ∈ O, ContDiffAt ℝ ∞ (G z) φ₀) ∧ AnalyticOnNhd ℂ (fun z => G z φ₀) O) ∧
      ∀ v : E, stH_An O φ₀ m fun z y => fderiv ℝ (G z) y v
variable {F G : (Fin n → ℂ) → E → ℂ}

theorem stH_An.zero {m : ℕ} (h : stH_An O φ₀ m G) : (∀ z ∈ O, ContDiffAt ℝ ∞ (G z) φ₀) ∧ AnalyticOnNhd ℂ (fun z => G z φ₀) O := by
  cases m with
  | zero => exact h
  | succ m => exact h.1
theorem stH_An.sm {m : ℕ} (h : stH_An O φ₀ m G) : ∀ z ∈ O, ContDiffAt ℝ ∞ (G z) φ₀ := h.zero.1
theorem stH_An.an {m : ℕ} (h : stH_An O φ₀ m G) : AnalyticOnNhd ℂ (fun z => G z φ₀) O := h.zero.2
theorem stH_An.pred : ∀ {m : ℕ} {G : (Fin n → ℂ) → E → ℂ}, stH_An O φ₀ (m + 1) G → stH_An O φ₀ m G
  | 0, _, h => h.1
  | _ + 1, _, h => ⟨h.1, fun v => (h.2 v).pred⟩
private theorem an_congr0 (hG : ∀ z ∈ O, F z =ᶠ[𝓝 φ₀] G z) (h : (∀ z ∈ O, ContDiffAt ℝ ∞ (G z) φ₀) ∧ AnalyticOnNhd ℂ (fun z => G z φ₀) O)
    (hO : IsOpen O) : (∀ z ∈ O, ContDiffAt ℝ ∞ (F z) φ₀) ∧ AnalyticOnNhd ℂ (fun z => F z φ₀) O :=
  ⟨fun z hz => (h.1 z hz).congr_of_eventuallyEq (hG z hz), h.2.congr hO fun z hz => (hG z hz).eq_of_nhds.symm⟩
theorem stH_An.congr (hO : IsOpen O) : ∀ {m : ℕ} {F G : (Fin n → ℂ) → E → ℂ}, (∀ z ∈ O, F z =ᶠ[𝓝 φ₀] G z) → stH_An O φ₀ m G → stH_An O φ₀ m F
  | 0, _, _, hG, h => an_congr0 hG h hO
  | _ + 1, _, _, hG, h => ⟨an_congr0 hG h.1 hO, fun v => (h.2 v).congr hO fun z hz => (hG z hz).fderiv.fun_comp fun T => T v⟩
theorem stH_dsm {g : E → ℂ} (h : ContDiffAt ℝ ∞ g φ₀) (v : E) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ g y v) φ₀ :=
  (h.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const
theorem stH_ev {g : E → ℂ} (h : ContDiffAt ℝ ∞ g φ₀) : ∀ᶠ y in 𝓝 φ₀, DifferentiableAt ℝ g y := by
  have h1 : ContDiffAt ℝ 1 g φ₀ := h.of_le (by exact_mod_cast le_top)
  filter_upwards [h1.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
/-- A fixed function. -/
theorem stH_An_const : ∀ {m : ℕ} {g : E → ℂ}, ContDiffAt ℝ ∞ g φ₀ → stH_An O φ₀ m fun _ => g
  | 0, _, h => ⟨fun _ _ => h, analyticOnNhd_const⟩
  | _ + 1, _, h => ⟨⟨fun _ _ => h, analyticOnNhd_const⟩, fun v => stH_An_const (stH_dsm h v)⟩
/-- A coefficient. -/
theorem stH_An_coef : ∀ {m : ℕ} {a : (Fin n → ℂ) → ℂ}, AnalyticOnNhd ℂ a O → stH_An O φ₀ m fun z _ => a z
  | 0, _, h => ⟨fun _ _ => contDiffAt_const, h⟩
  | m + 1, _, h => ⟨⟨fun _ _ => contDiffAt_const, h⟩, fun v => by
      simp only [fderiv_fun_const, zero_apply, Pi.zero_apply]
      exact stH_An_const (m := m) (g := fun _ => (0 : ℂ)) contDiffAt_const⟩
theorem stH_An.add (hO : IsOpen O) : ∀ {m : ℕ} {F G : (Fin n → ℂ) → E → ℂ}, stH_An O φ₀ m F → stH_An O φ₀ m G → stH_An O φ₀ m fun z y => F z y + G z y
  | 0, _, _, h, h' => ⟨fun z hz => (h.1 z hz).add (h'.1 z hz), h.2.add h'.2⟩
  | _ + 1, _, _, h, h' => ⟨⟨fun z hz => (h.1.1 z hz).add (h'.1.1 z hz), h.1.2.add h'.1.2⟩, fun v =>
      ((h.2 v).add hO (h'.2 v)).congr hO fun z hz => by
        filter_upwards [stH_ev (h.1.1 z hz), stH_ev (h'.1.1 z hz)] with y a b
        rw [fderiv_fun_add a b]; rfl⟩
theorem stH_An.mul (hO : IsOpen O) : ∀ {m : ℕ} {F G : (Fin n → ℂ) → E → ℂ}, stH_An O φ₀ m F → stH_An O φ₀ m G → stH_An O φ₀ m fun z y => F z y * G z y
  | 0, _, _, h, h' => ⟨fun z hz => (h.1 z hz).mul (h'.1 z hz), h.2.mul h'.2⟩
  | _ + 1, _, _, h, h' => ⟨⟨fun z hz => (h.1.1 z hz).mul (h'.1.1 z hz), h.1.2.mul h'.1.2⟩, fun v =>
      ((h.pred.mul hO (h'.2 v)).add hO (h'.pred.mul hO (h.2 v))).congr hO fun z hz => by
        filter_upwards [stH_ev (h.1.1 z hz), stH_ev (h'.1.1 z hz)] with y a b
        rw [fderiv_fun_mul a b]; rfl⟩
theorem stH_An.sum (hO : IsOpen O) {m : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℂ) → E → ℂ} (h : ∀ i ∈ s, stH_An O φ₀ m (F i)) :
    stH_An O φ₀ m fun z y => ∑ i ∈ s, F i z y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stH_An_const (m := m) (g := fun _ => (0 : ℂ)) contDiffAt_const
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add hO (ih fun i hi => h i (mem_insert_of_mem hi))
theorem stH_An.prod (hO : IsOpen O) {m : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℂ) → E → ℂ} (h : ∀ i ∈ s, stH_An O φ₀ m (F i)) :
    stH_An O φ₀ m fun z y => ∏ i ∈ s, F i z y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stH_An_const (m := m) (g := fun _ => (1 : ℂ)) contDiffAt_const
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul hO (ih fun i hi => h i (mem_insert_of_mem hi))
theorem stH_An.cexp (hO : IsOpen O) : ∀ {m : ℕ} {F : (Fin n → ℂ) → E → ℂ}, stH_An O φ₀ m F → stH_An O φ₀ m fun z y => Complex.exp (F z y)
  | 0, _, h => ⟨fun z hz => (h.1 z hz).cexp, h.2.cexp⟩
  | _ + 1, _, h => ⟨⟨fun z hz => (h.1.1 z hz).cexp, h.1.2.cexp⟩, fun v =>
      (h.pred.cexp hO |>.mul hO (h.2 v)).congr hO fun z hz => by
        filter_upwards [stH_ev (h.1.1 z hz)] with y a
        rw [a.hasFDerivAt.cexp.fderiv]; rfl⟩
theorem stH_An.inv (hO : IsOpen O) : ∀ {m : ℕ} {F : (Fin n → ℂ) → E → ℂ}, stH_An O φ₀ m F → (∀ z ∈ O, F z φ₀ ≠ 0) → stH_An O φ₀ m fun z y => (F z y)⁻¹
  | 0, _, h, h0 => ⟨fun z hz => (h.1 z hz).inv (h0 z hz), h.2.inv h0⟩
  | m + 1, F, h, h0 => ⟨⟨fun z hz => (h.1.1 z hz).inv (h0 z hz), h.1.2.inv h0⟩, fun v => by
      have h1 := h.pred.inv hO h0
      refine (((stH_An_const (m := m) (g := fun _ => (-1 : ℂ)) contDiffAt_const).mul hO (h1.mul hO h1)).mul hO (h.2 v)).congr hO fun z hz => ?_
      filter_upwards [stH_ev (h.1.1 z hz), (h.1.1 z hz).continuousAt.eventually_ne (h0 z hz)] with y a b
      have h2 := ((hasDerivAt_inv b).hasFDerivAt.restrictScalars ℝ).comp y a.hasFDerivAt
      have h3 : fderiv ℝ (fun y => (F z y)⁻¹) y v = fderiv ℝ (F z) y v * -(F z y ^ 2)⁻¹ := by
        have h4 : fderiv ℝ (fun y => (F z y)⁻¹) y = _ := h2.fderiv
        rw [h4]; rfl
      rw [h3]; field_simp⟩

/-- One derivative more. -/
theorem stH_iter_succ {g : E → ℂ} (h : ContDiffAt ℝ ∞ g φ₀) (k : ℕ) (f : Fin (k + 1) → E) :
    iteratedFDeriv ℝ (k + 1) g φ₀ f = iteratedFDeriv ℝ k (fun y => fderiv ℝ g y (f (Fin.last k))) φ₀ (Fin.init f) := by
  rw [iteratedFDeriv_succ_apply_right]
  have h1 : ContDiffAt ℝ k (fun y => fderiv ℝ g y) φ₀ := (h.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).of_le (by exact_mod_cast le_top)
  have := ContinuousLinearMap.iteratedFDeriv_comp_left (ContinuousLinearMap.apply ℝ ℂ (f (Fin.last k))) h1 (i := k) le_rfl
  change _ = iteratedFDeriv ℝ k (⇑(ContinuousLinearMap.apply ℝ ℂ (f (Fin.last k))) ∘ fun y => fderiv ℝ g y) φ₀ _
  rw [this]; rfl
theorem stH_An.iter : ∀ {m : ℕ} {G : (Fin n → ℂ) → E → ℂ}, IsOpen O → stH_An O φ₀ m G → ∀ k ≤ m, ∀ f, AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ k (G z) φ₀ f) O
  | _, _, _, h, 0, _, f => by simpa using h.an
  | 0, _, _, _, _ + 1, hk, _ => absurd hk (by omega)
  | _ + 1, _, hO, h, k + 1, hk, f => ((h.2 (f (Fin.last k))).iter hO k (by omega) (Fin.init f)).congr hO fun z hz =>
      (stH_iter_succ (h.sm z hz) k f).symm
theorem stH_An_of : ∀ {m : ℕ} {G : (Fin n → ℂ) → E → ℂ}, IsOpen O → (∀ z ∈ O, ContDiffAt ℝ ∞ (G z) φ₀) →
    (∀ k ≤ m, ∀ f, AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ k (G z) φ₀ f) O) → stH_An O φ₀ m G
  | 0, _, _, h, ha => ⟨h, by simpa using ha 0 le_rfl 0⟩
  | _ + 1, _, hO, h, ha => ⟨⟨h, by simpa using ha 0 (Nat.zero_le _) 0⟩, fun v => stH_An_of hO (fun z hz => stH_dsm (h z hz) v) fun k hk f =>
      (ha (k + 1) (by omega) (Fin.snoc (α := fun _ => E) f v)).congr hO fun z hz => by
        simp only [stH_iter_succ (h z hz), Fin.snoc_last, Fin.init_snoc]⟩
end
end Rg
