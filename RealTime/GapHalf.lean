import RealTime.GapBridge2
import RealTime.GapBridge4
import RealTime.GapRefl
import DSTriviality.BridgeAdS3

/-!
# The reflection inequality on the half-space lattice, and in the continuum
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Dom FlatTriviality
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)
open DSTriviality.Phi4 (Cfg)

section half
variable {ρ ρ' : Measure ℝ} (g : Good ρ ρ') (g2 : Good2 ρ ρ') {K : ℝ → ℝ → Site → Site → ℝ} (hK : ∀ J x y, 0 ≤ J → HS x → HS y → K J (-2) x y = fl J.toNNReal x y)

include g in
lemma lim_flat {J : ℝ} (hJ : 0 ≤ J) {μ : ProbabilityMeasure (Site → ℝ)} (hμ : State ρ J μ) : IsLim g.nice.law (fl J.toNNReal) (fun _ => True) μ := by
  obtain ⟨m, hm, st⟩ := hμ
  refine ⟨_, exh_cube hm, (lim_iff g.nice g.same).2 fun F => ?_⟩
  simpa only [flat_K ρ hJ] using st F

include g in
lemma lim_half {k : Site → Site → ℝ} {σ : ProbabilityMeasure (Site → ℝ)} (hσ : AdsState ρ k σ) : IsLim g.nice.law k HS σ := by
  obtain ⟨m, hm, st⟩ := hσ
  exact ⟨_, exh_half hm, (lim_iff g.nice g.same).2 st⟩

include hK in
lemma half_below {J : ℝ} (hJ : 0 ≤ J) : Below J.toNNReal (K J (-2)) HS :=
  ⟨fun x y hx hy _ => by rw [hK J x y hJ hx hy]; exact fl_nonneg _ _, fun x y hx hy => (hK J x y hJ hx hy).le, fun x y hx hy => by rw [hK J x y hJ hx hy, hK J y x hJ hy hx]; exact fl_symm _ _⟩

lemma lin_two (x : Site) (φ : Cfg) {s : Finset Z4} (hx : x ∈ s) : lin s (fun z => if z = x then 1 else 0) φ = φ x := by
  unfold lin
  simp [ite_mul, Finset.sum_ite_eq', hx]

include g g2 hK in
theorem refl_half : ReflHalf ρ K := fun J hJ μ σ hμ hσ x y hx hy => by
  classical
  have N := g.nice
  obtain ⟨M, hM⟩ := g.bdd J.toNNReal
  have lμ := lim_flat g hJ hμ
  have lσ := lim_half g hσ
  have B := half_below hK hJ
  have e : ∀ x y : Site, (fun φ : Cfg => φ x * φ y) = fun φ => lin {x, y} (fun z => if z = x then 1 else 0) φ * lin {x, y} (fun z => if z = y then 1 else 0) φ := fun x y => by
    ext φ; rw [lin_two x φ (by simp), lin_two y φ (by simp)]

  have iσ : Integrable (fun φ : Cfg => φ x * φ y) (σ : Measure Cfg) := by rw [e]; exact lim_int N B hM lσ ((lin_loc _ _).mul (lin_loc _ _))
  have iμ : ∀ x y : Site, Integrable (fun φ : Cfg => φ x * φ y) (μ : Measure Cfg) := fun x y => by rw [e]; exact lim_int N (below_fl _) hM lμ ((lin_loc _ _).mul (lin_loc _ _))
  have sm : ∀ (x y : Site) (P : Z4 → Z4 → ℝ), ∑ u ∈ ({x, y} : Finset Z4), ∑ v ∈ ({x, y} : Finset Z4), (if u = x then (1 : ℝ) else 0) * (if v = y then 1 else 0) * P u v = P x y := fun x y P => by
    rw [Finset.sum_eq_single_of_mem x (by simp) fun u _ hu => by simp [hu], Finset.sum_eq_single_of_mem y (by simp) fun v _ hv => by simp [hv]]
    simp
  have fμ : ∀ x y : Site, ∫ φ : Cfg, φ x * φ y ∂(μ : Measure Cfg) = GJ ρ' J.toNNReal (x - y) := fun x y => by
    have := flat_two2 N (g2.fin _) hM lμ {x, y} (fun z => if z = x then 1 else 0) fun z => if z = y then 1 else 0
    rw [sm x y fun u v => GJ ρ' J.toNNReal (u - v)] at this
    rw [← this]
    exact congrArg (fun F : Cfg → ℝ => ∫ φ, F φ ∂(μ : Measure Cfg)) (e x y)
  have key := half_two2 N (g2.fin _) hM g2.refl (fun x y hx hy => hK J x y hJ hx hy) lσ (s := {x, y}) (fun z hz => by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.1 hz]; exact hy)
    (w := fun z => if z = x then 1 else 0) (v := fun z => if z = y then 1 else 0) (fun z => by positivity) fun z => by positivity
  rw [sm x y fun u v => GJ ρ' J.toNNReal (u - v), sm x y fun u v => GJ ρ' J.toNNReal (u - flp v)] at key
  have e2 : ∫ φ : Cfg, φ x * φ y ∂(σ : Measure Cfg) = ∫ φ, lin {x, y} (fun z => if z = x then 1 else 0) φ * lin {x, y} (fun z => if z = y then 1 else 0) φ ∂(σ : Measure Cfg) :=
    congrArg (fun F : Cfg → ℝ => ∫ φ, F φ ∂(σ : Measure Cfg)) (e x y)
  refine ⟨iσ, iμ x y, iμ x (flp y), ?_, ?_⟩
  · rw [fμ, fμ, e2]; exact key.1
  · rw [fμ, e2]; exact key.2

end half
end RealTime.Gap
