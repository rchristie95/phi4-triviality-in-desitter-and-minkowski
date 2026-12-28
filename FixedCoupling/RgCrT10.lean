import FixedCoupling.RgStFinal
/-!
# Continuity of one step, part 1: convergence of functions with their derivatives

`crT_L m F F₀`: the functions `F n` are smooth and their derivatives up to order `m` converge to those of `F₀`, locally uniformly, in the form
`D^k F_n(y) - D^k F₀(y) → 0` for `n → ∞`, `y → x`. The class is stable under sums, products, derivatives, and composition with smooth functions.
-/
open Finset Filter
open scoped ContDiff Topology
namespace Rg
section
variable {E A B C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

def crT_N (m : ℕ) (G : ℕ → E → A) : Prop :=
  ∀ k ≤ m, ∀ x, Tendsto (fun p : ℕ × E => ‖iteratedFDeriv ℝ k (G p.1) p.2‖) (atTop ×ˢ 𝓝 x) (𝓝 0)
def crT_Bd (m : ℕ) (G : ℕ → E → A) : Prop :=
  ∀ k ≤ m, ∀ x, ∃ C : ℝ, ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 x, ‖iteratedFDeriv ℝ k (G p.1) p.2‖ ≤ C
structure crT_L (m : ℕ) (F : ℕ → E → A) (F₀ : E → A) : Prop where
  s : ∀ n, ContDiff ℝ ∞ (F n)
  s0 : ContDiff ℝ ∞ F₀
  nul : crT_N m fun n x => F n x - F₀ x

theorem crT_ca {F : E → A} (h : ContDiff ℝ ∞ F) (k : ℕ) (x : E) : ContDiffAt ℝ k F x := (contDiff_infty.1 h k).contDiffAt
theorem crT_N.add {m : ℕ} {G G' : ℕ → E → A} (s : ∀ n, ContDiff ℝ ∞ (G n)) (s' : ∀ n, ContDiff ℝ ∞ (G' n)) (h : crT_N m G) (h' : crT_N m G') :
    crT_N m fun n x => G n x + G' n x := fun k hk x => by
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) (by simpa using (h k hk x).add (h' k hk x))
  have : iteratedFDeriv ℝ k (fun x => G p.1 x + G' p.1 x) p.2 = iteratedFDeriv ℝ k (G p.1) p.2 + iteratedFDeriv ℝ k (G' p.1) p.2 :=
    iteratedFDeriv_add_apply (crT_ca (s _) _ _) (crT_ca (s' _) _ _)
  rw [this]; exact norm_add_le _ _
theorem crT_N.bd {m : ℕ} {G : ℕ → E → A} (h : crT_N m G) : crT_Bd m G := fun k hk x =>
  ⟨1, ((h k hk x).eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le⟩
theorem crT_Bd.const {m : ℕ} {F : E → A} (h : ContDiff ℝ ∞ F) : crT_Bd m fun _ => F := fun k _ x => by
  have c : Continuous fun y => ‖iteratedFDeriv ℝ k F y‖ := ((contDiff_infty.1 h k).continuous_iteratedFDeriv le_rfl).norm
  refine ⟨‖iteratedFDeriv ℝ k F x‖ + 1, ?_⟩
  exact ((c.tendsto x).comp tendsto_snd).eventually (ge_mem_nhds (by linarith))
theorem crT_Bd.add {m : ℕ} {G G' : ℕ → E → A} (s : ∀ n, ContDiff ℝ ∞ (G n)) (s' : ∀ n, ContDiff ℝ ∞ (G' n)) (h : crT_Bd m G) (h' : crT_Bd m G') :
    crT_Bd m fun n x => G n x + G' n x := fun k hk x => by
  obtain ⟨a, h⟩ := h k hk x
  obtain ⟨b, h'⟩ := h' k hk x
  refine ⟨a + b, ?_⟩
  filter_upwards [h, h'] with p h h'
  have : iteratedFDeriv ℝ k (fun x => G p.1 x + G' p.1 x) p.2 = iteratedFDeriv ℝ k (G p.1) p.2 + iteratedFDeriv ℝ k (G' p.1) p.2 :=
    iteratedFDeriv_add_apply (crT_ca (s _) _ _) (crT_ca (s' _) _ _)
  rw [this]; exact (norm_add_le _ _).trans (add_le_add h h')
theorem crT_L.bd {m : ℕ} {F : ℕ → E → A} {F₀ : E → A} (h : crT_L m F F₀) : crT_Bd m F := by
  have := crT_Bd.add (fun n => (h.s n).sub h.s0) (fun _ => h.s0) h.nul.bd (crT_Bd.const (m := m) h.s0)
  simpa using this
/-- A bilinear map of a null sequence and a bounded one. -/
theorem crT_N.bil {m : ℕ} (b : A →L[ℝ] B →L[ℝ] C) {G : ℕ → E → A} {H : ℕ → E → B} (s : ∀ n, ContDiff ℝ ∞ (G n)) (s' : ∀ n, ContDiff ℝ ∞ (H n))
    (h : crT_N m G) (h' : crT_Bd m H) : crT_N m fun n x => b (G n x) (H n x) := fun k hk x => by
  choose c hc using fun i : ℕ => fun hi : i ≤ m => h' i hi x
  have key : Tendsto (fun p : ℕ × E => ‖b‖ * ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (G p.1) p.2‖ * ‖iteratedFDeriv ℝ (k - i) (H p.1) p.2‖)
      (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    have : Tendsto (fun p : ℕ × E => ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (G p.1) p.2‖ * ‖iteratedFDeriv ℝ (k - i) (H p.1) p.2‖)
        (atTop ×ˢ 𝓝 x) (𝓝 (∑ i ∈ range (k + 1), 0)) := by
      refine tendsto_finsetSum _ fun i hi => ?_
      have hi' : i ≤ m := by have := mem_range.1 hi; omega
      have hk' : k - i ≤ m := by omega
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
        (by simpa using ((h i hi' x).const_mul (k.choose i : ℝ)).mul_const (c (k - i) hk'))
      filter_upwards [hc (k - i) hk'] with p hp
      gcongr
    simpa using this.const_mul ‖b‖
  exact squeeze_zero (fun _ => norm_nonneg _) (fun p => b.norm_iteratedFDeriv_le_of_bilinear (s _) (s' _) p.2 (N := ∞) (by exact_mod_cast le_top)) key
theorem crT_L.add {m : ℕ} {F G : ℕ → E → A} {F₀ G₀ : E → A} (h : crT_L m F F₀) (h' : crT_L m G G₀) : crT_L m (fun n => F n + G n) (F₀ + G₀) :=
  ⟨fun n => (h.s n).add (h'.s n), h.s0.add h'.s0, by
    have := h.nul.add (fun n => (h.s n).sub h.s0) (fun n => (h'.s n).sub h'.s0) h'.nul
    refine (congrArg (crT_N m) ?_).mp this
    funext n x; simp only [Pi.add_apply]; abel⟩
theorem crT_L.congr {m : ℕ} {F G : ℕ → E → A} {F₀ G₀ : E → A} (h : crT_L m F F₀) (e : ∀ n, G n = F n) (e0 : G₀ = F₀) : crT_L m G G₀ := by
  rw [e0, funext e]; exact h
theorem crT_L.const {m : ℕ} {F : E → A} (h : ContDiff ℝ ∞ F) : crT_L m (fun _ => F) F :=
  ⟨fun _ => h, h, fun k _ x => by
    have : (fun p : ℕ × E => ‖iteratedFDeriv ℝ k (fun x => F x - F x) p.2‖) = fun _ => 0 := by
      funext p; simp only [sub_self]
      rcases k with _ | k
      · simp
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
    rw [this]; exact tendsto_const_nhds⟩
theorem crT_L.bil {m : ℕ} (b : A →L[ℝ] B →L[ℝ] C) {F : ℕ → E → A} {G : ℕ → E → B} {F₀ : E → A} {G₀ : E → B} (h : crT_L m F F₀) (h' : crT_L m G G₀) :
    crT_L m (fun n x => b (F n x) (G n x)) fun x => b (F₀ x) (G₀ x) := by
  have q : ∀ {F : E → A} {G : E → B}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → ContDiff ℝ ∞ fun x => b (F x) (G x) := fun a c =>
    (b.contDiff.comp a).clm_apply c
  refine ⟨fun n => q (h.s n) (h'.s n), q h.s0 h'.s0, ?_⟩
  have h1 := h.nul.bil b (fun n => (h.s n).sub h.s0) h'.s h'.bd
  have h2 := h'.nul.bil b.flip (fun n => (h'.s n).sub h'.s0) (fun _ => h.s0) (crT_Bd.const (m := m) h.s0)
  have := h1.add (fun n => q ((h.s n).sub h.s0) (h'.s n)) (fun n => q h.s0 ((h'.s n).sub h'.s0)) h2
  refine (congrArg (crT_N m) ?_).mp this
  funext n x
  rw [show b (F n x - F₀ x) (G n x) = b (F n x) (G n x) - b (F₀ x) (G n x) by rw [map_sub]; rfl,
    map_sub (b (F₀ x))]
  abel
theorem crT_L.zero_of {m : ℕ} {F : ℕ → E → A} {F₀ : E → A} (h : crT_L m F F₀) : crT_L 0 F F₀ := ⟨h.s, h.s0, fun k hk => h.nul k (hk.trans (Nat.zero_le _))⟩
theorem crT_L.mono {m m' : ℕ} {F : ℕ → E → A} {F₀ : E → A} (h : crT_L m F F₀) (hm : m' ≤ m) : crT_L m' F F₀ := ⟨h.s, h.s0, fun k hk => h.nul k (hk.trans hm)⟩
/-- Convergence of the values, `n → ∞` and `y → x` together. -/
theorem crT_L.cc {m : ℕ} {F : ℕ → E → A} {F₀ : E → A} (h : crT_L m F F₀) (x : E) :
    Tendsto (fun p : ℕ × E => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (F₀ x)) := by
  have h1 := h.nul 0 (Nat.zero_le _) x
  simp only [norm_iteratedFDeriv_zero] at h1
  have h2 := (tendsto_zero_iff_norm_tendsto_zero.2 h1).add ((h.s0.continuous.tendsto x).comp (tendsto_snd (f := (atTop : Filter ℕ))))
  simpa using h2
theorem crT_fd {F : E → A} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fderiv ℝ F) := h.fderiv_right (by simp)
theorem crT_L.fd {m : ℕ} {F : ℕ → E → A} {F₀ : E → A} (h : crT_L (m + 1) F F₀) : crT_L m (fun n => fderiv ℝ (F n)) (fderiv ℝ F₀) :=
  ⟨fun n => crT_fd (h.s n), crT_fd h.s0, fun k hk x => by
    refine (h.nul (k + 1) (by omega) x).congr fun p => ?_
    rw [← norm_iteratedFDeriv_fderiv]
    congr 2; funext y
    exact fderiv_fun_sub ((h.s _).differentiable (by simp) y) (h.s0.differentiable (by simp) y)⟩
theorem crT_L.of_fd {m : ℕ} {F : ℕ → E → A} {F₀ : E → A} (h : crT_L 0 F F₀) (h' : crT_L m (fun n => fderiv ℝ (F n)) (fderiv ℝ F₀)) : crT_L (m + 1) F F₀ :=
  ⟨h.s, h.s0, fun k hk x => by
    rcases k with _ | k
    · exact h.nul 0 le_rfl x
    refine (h'.nul k (by omega) x).congr fun p => ?_
    rw [← norm_iteratedFDeriv_fderiv]
    congr 2; funext y
    exact (fderiv_fun_sub ((h.s _).differentiable (by simp) y) (h.s0.differentiable (by simp) y)).symm⟩
theorem crT_L0 {F : ℕ → E → A} {F₀ : E → A} (s : ∀ n, ContDiff ℝ ∞ (F n)) (s0 : ContDiff ℝ ∞ F₀)
    (h : ∀ x, Tendsto (fun p : ℕ × E => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (F₀ x))) : crT_L 0 F F₀ :=
  ⟨s, s0, fun k hk x => by
    obtain rfl : k = 0 := by omega
    simp only [norm_iteratedFDeriv_zero]
    have := (h x).sub ((s0.continuous.tendsto x).comp (tendsto_snd (f := (atTop : Filter ℕ))))
    simpa using tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using this)⟩
end
/-- **Composition with a fixed smooth function.** -/
theorem crT_L.comp {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A] (m : ℕ) {F : ℕ → E → A} {F₀ : E → A}
    (h : crT_L m F F₀) : ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {g : A → B}, ContDiff ℝ ∞ g → crT_L m (fun n x => g (F n x)) fun x => g (F₀ x) := by
  induction m with
  | zero =>
    intro B _ _ g hg
    exact crT_L0 (fun n => hg.comp (h.s n)) (hg.comp h.s0) fun x => (hg.continuous.tendsto _).comp (h.cc x)
  | succ m ih =>
    intro B _ _ g hg
    refine crT_L.of_fd (crT_L0 (fun n => hg.comp (h.s n)) (hg.comp h.s0) fun x => (hg.continuous.tendsto _).comp (h.cc x)) ?_
    have h1 := ih (h.mono (Nat.le_succ m)) (crT_fd hg)
    have h2 := h1.bil (ContinuousLinearMap.compL ℝ E A B) h.fd
    refine h2.congr (fun n => ?_) ?_
    · funext x; exact fderiv_comp x (hg.differentiable (by simp) _) ((h.s n).differentiable (by simp) x)
    · funext x; exact fderiv_comp x (hg.differentiable (by simp) _) (h.s0.differentiable (by simp) x)
end Rg
