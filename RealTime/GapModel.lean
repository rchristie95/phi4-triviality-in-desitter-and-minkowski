import DSTriviality.SphOffset
import DSTriviality.BridgeRight
import DSTriviality.Exist

/-!
# What is used of a model

`Mod ρ ρ'`: the facts about one single-spin measure `ρ` that the statements of `GapStatement.lean` need, in terms of the normalised law `ρ'` of the proofs.
`mod_ising`, `mod_phi` prove them for Ising and for `φ⁴` spins.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current FlatTriviality
open DSTriviality.Spin (Law ising_law)
open DSTriviality.GS (LiebLaw lieb_ising lieb_phi nphi nphi_law cp cp_bond)
open DSTriviality.S4 (qa lat)

structure Mod (ρ ρ' : Measure ℝ) : Prop where
  law : Law ρ'
  lieb : LiebLaw ρ'
  fin : ∀ J x, SS ρ' J x ≠ ∞
  bdd : BddAbove (Sub ρ')
  dcp : DCPLaw ρ'
  pos : ∀ J, 0 < J → 0 < SS ρ' J 0
  crit : ∀ J, Critical ρ J ↔ J = Jc ρ'
  le : ∀ J, AtMostCritical ρ J → J.toNNReal ≤ Jc ρ'
  ex2 : ∃ μ, State ρ (Jc ρ') μ
  two : ∀ J, 0 ≤ J → TwoPoint ρ J fun x => GJ ρ' J.toNNReal x
  pd : ∀ J : ℝ≥0, 0 < J → J ≤ Jc ρ' → Two (GJ ρ' J)
  char : ∀ (J : ℕ → ℝ) (L : ℕ → ℕ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, AtMostCritical ρ (J n)) → Tendsto L atTop atTop → (∀ n, State ρ (J n) (μ n)) → ∀ f : Test,
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * T (μ n) (L n) f φ) ∂(μ n : Measure (Site → ℝ)) - (Real.exp (-(cov (GJ ρ' (J n).toNNReal) (L n) f f) / 2) : ℂ)) atTop (𝓝 0)
  unit : ∀ a μ, 0 < a → a ≤ 1 → State ρ (Jc ρ') μ → unitS (Jc ρ') a μ = a ^ 6 * Jc ρ' * qa (GJ ρ' (Jc ρ')) a 1
  gs : ∀ (a : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (Site → ℝ)), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, State ρ (Jc ρ') (μ n)) → ∀ (h : ℕ → Z4 → ℝ) (H : ℝ), (∀ n x, |h n x| ≤ H) →
    Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * ((a n ^ 3 * √(Jc ρ' : ℝ) * ∑' x : Site, conf (fun i => a n * x i) ^ 3 * h n x * φ x) / √(unitS (Jc ρ') (a n) (μ n)) : ℝ)) ∂(μ n : Measure (Site → ℝ))
      - (Real.exp (-(qa (GJ ρ' (Jc ρ')) (a n) (h n) / qa (GJ ρ' (Jc ρ')) (a n) 1) / 2) : ℂ)) atTop (𝓝 0)

/-- The sphere with an offset. -/
def Off (ρ ρ' : Measure ℝ) (K : ℝ → ℝ → ℝ → Site → Site → ℝ) : Prop := ∀ a t : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → (∀ n, 0 ≤ t n) →
  (∀ f g : Test, Tendsto (fun n => cov (GJ ρ' (Jc ρ')) ⌊1 / a n⌋₊ f g) atTop (𝓝 (free f g))) → ∀ μ σ : ℕ → ProbabilityMeasure (Site → ℝ), (∀ n, State ρ (Jc ρ') (μ n)) →
  (∀ n, StateK ρ (K (Jc ρ') (a n) (2 - t n)) (σ n)) → Tendsto (fun n => t n * unitS (Jc ρ') (a n) (μ n)) atTop (𝓝 0) →
    Tendsto (fun n => (∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ))) / ∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(μ n : Measure (Site → ℝ))) atTop (𝓝 1) ∧
    ∀ h : C(S4, ℝ), Tendsto (fun n => ∫ φ, Complex.exp (Complex.I * sphT (σ n) (a n) h φ) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (Real.exp (-(sphCov h h) / 2)))

lemma ww_sum (J : ℝ≥0) (a : ℝ) (h : Z4 → ℝ) (φ : Site → ℝ) : ∑' x, Current.ww J a h x * φ x = a ^ 3 * √J * ∑' x : Site, conf (fun i => a * x i) ^ 3 * h x * φ x := by
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  unfold Current.ww
  rw [S4.Om_W]
  change a ^ 3 * √J * S4.W (S4.pa a x) ^ 3 * h x * φ x = a ^ 3 * √J * (S4.W (S4.pa a x) ^ 3 * h x * φ x)
  ring

/-! ### Ising -/

set_option maxHeartbeats 1000000 in
theorem mod_ising : Mod isingSpin (Spin.ising 1) where
  law := ising_law 1
  lieb := lieb_ising
  fin := fin_ising
  bdd := bdd_ising
  dcp := dcp_ising
  pos := fun J J0 => ising_pos J0 0
  crit := crit_iff (ising_law 1) lieb_ising fin_ising bdd_ising
  le := fun J h => le_Jc (ising_law 1) bdd_ising h
  ex2 := states_ising _ NNReal.zero_le_coe
  two := fun J hJ => by
    have := two_point (ising_law 1) fin_ising J.toNNReal
    rwa [Real.coe_toNNReal _ hJ] at this
  pd := fun J J0 hJ => by
    obtain ⟨μ, hμ⟩ := Current.exists_state (J := J) (t := 0) (a := 1)
    exact ising_two J0 hJ hμ
  char := fun J L μ hJ hL hμ f => by
    choose μ' s e using fun n => ising_state (J := (J n).toNNReal) (μ := μ n) (by rw [Real.coe_toNNReal _ (hJ n).1.le]; exact hμ n)
    refine (ising_char hL (fun n => Real.toNNReal_pos.2 (hJ n).1) (fun n => le_Jc (ising_law 1) bdd_ising (hJ n)) s f).congr fun n => ?_
    congr 1
    rw [e n, inc_emb.measurableEmbedding.integral_map]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change Complex.exp _ = Complex.exp _
    congr 3
    unfold isT T isSig Sig Flat.pt
    rw [e n, inc_emb.measurableEmbedding.integral_map, one_div, inv_mul_eq_div]; rfl
  unit := fun a μ a0 a1 hμ => by
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit (ising_law 1) lieb_ising fin_ising bdd_ising
    obtain ⟨μ', s, e⟩ := ising_state (J := Jc (Spin.ising 1)) hμ
    unfold unitS
    rw [e, inc_emb.measurableEmbedding.integral_map, ← S4.sq_unit, ← S4.ising_S a0 a1 le_rfl (is_state a s), ← S_eq a0 a1 le_rfl (is_state a s), S4.ising_var F'.C3 a0 a1 s (M := 1) fun x => by simp]
  gs := fun a μ ap a0 hμ h H hh => by
    set J := Jc (Spin.ising 1) with hJ
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit (ising_law 1) lieb_ising fin_ising bdd_ising
    have C3 : Mono4 (GJ (Spin.ising 1) J) := F'.C3
    have J0 : 0 < J := Jc_pos (ising_law 1) lieb_ising fin_ising bdd_ising
    choose μ' s e using fun n => ising_state (J := J) (μ := μ n) (hμ n)
    obtain ⟨t₀, p, Sig, Tr⟩ := ising_small
    have T : Triv a (fun _ => 0) fun _ => J := (Tr a0 (Eventually.of_forall fun n => ⟨ap n, le_rfl, p.le⟩)).2
    refine (ising_gauss T (Eventually.of_forall fun n => is_state (a n) (s n)) hh 1).congr' ?_
    filter_upwards [a0.eventually_le_const one_pos] with n h1
    have e1 := S_eq (ap n) h1 le_rfl (is_state (a n) (s n))
    have v1 := S4.ising_var C3 (ap n) h1 (s n) (h := 1) (M := 1) fun x => by simp
    have vf := S4.ising_var C3 (ap n) h1 (s n) (hh n)
    have c : 0 < a n ^ 6 * (J : ℝ) := by have := ap n; have : (0 : ℝ) < J := J0; positivity
    have S : unitS J (a n) (μ n) = Sr J 0 (a n) := by
      unfold unitS
      rw [e n, inc_emb.measurableEmbedding.integral_map, S4.ising_S (ap n) h1 le_rfl (is_state (a n) (s n)), S4.sq_unit]
    congr 1
    · rw [e n, inc_emb.measurableEmbedding.integral_map]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      have : Current.Phi J (a n) (h n) σ = _ := ww_sum J (a n) (h n) (inc σ)
      dsimp only
      rw [← this, S, one_mul, mul_comm Complex.I]
    · rw [vf, ← e1, v1, mul_div_mul_left _ _ c.ne', one_pow, mul_one]

theorem off_ising : Off isingSpin (Spin.ising 1) bondK := fun a t a0 ha t0 H μ σ hμ hσ ts => by
  choose μ' s e using fun n => ising_state (J := Jc (Spin.ising 1)) (μ := μ n) (hμ n)
  choose σ' s' e' using fun n => ising_stateK (J := Jc (Spin.ising 1)) (t := t n) (a := a n) (fun x y => by rw [bondK_cp _ (t0 n), cp_bond]) (hσ n)
  obtain ⟨A, B⟩ := S4.ising_off ha a0 t0 H s s' (by
    refine ts.congr fun n => ?_
    unfold unitS; rw [e n, inc_emb.measurableEmbedding.integral_map])
  refine ⟨A.congr fun n => ?_, fun h => (B h).congr fun n => ?_⟩
  · rw [e n, e' n, inc_emb.measurableEmbedding.integral_map, inc_emb.measurableEmbedding.integral_map]
  · rw [e' n, inc_emb.measurableEmbedding.integral_map]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    unfold sphT
    simp only [e' n, inc_emb.measurableEmbedding.integral_map]

/-! ### `φ⁴` -/

section phi
variable {l : ℝ} (hl : 0 < l) (b : ℝ)
include hl

lemma state_crit {μ : ProbabilityMeasure (Site → ℝ)} (h : State (phiSpin l b) (Jc (nphi l (2 * b))) μ) : Phi4.IsState l (2 * b) (Jc (nphi l (2 * b))) 0 1 μ := by
  have J0 := Jc_pos (nphi_law hl) (lieb_phi hl (2 * b)) (fin_phi hl (2 * b)) (bdd_phi hl (2 * b))
  have := state_phi hl b (J := (Jc (nphi l (2 * b)) : ℝ)) J0 h
  rwa [Real.toNNReal_coe] at this

set_option maxHeartbeats 1000000 in
theorem mod_phi : Mod (phiSpin l b) (nphi l (2 * b)) where
  law := nphi_law hl
  lieb := lieb_phi hl _
  fin := fin_phi hl _
  bdd := bdd_phi hl _
  dcp := dcp_phi hl _
  pos := fun J J0 => phi_pos hl (2 * b) J0 0
  crit := crit_phi_eq hl b
  le := fun J h => crit_phi_le hl b h
  ex2 := states_phi hl b _ NNReal.zero_le_coe
  two := fun J hJ => two_phi hl b J hJ
  pd := fun J J0 hJ => by
    obtain ⟨μ, hμ⟩ := Phi4.exists_state (mu := 2 * b) (J := J) (t := 0) (a := 1) hl le_rfl
    exact phi_two hl J0 hJ hμ
  char := fun J L μ hJ hL hμ f => by
    refine (phi_char hl _ hL (fun n => Real.toNNReal_pos.2 (hJ n).1) (fun n => crit_phi_le hl b (hJ n)) (fun n => state_phi hl b (hJ n).1 (hμ n)) f).congr fun n => ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change Complex.exp _ = Complex.exp _
    congr 3
    unfold phT T phSig Sig Flat.pt
    rw [one_div, inv_mul_eq_div]; rfl
  unit := fun a μ a0 a1 hμ => by
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit (nphi_law hl) (lieb_phi hl (2 * b)) (fin_phi hl (2 * b)) (bdd_phi hl (2 * b))
    have s := state_crit hl b hμ
    unfold unitS
    rw [← S4.sq_unit, ← S4.phi_S hl (2 * b) a0 a1 le_rfl (ph_state a s), ← Phi4.S_eq a0 a1 le_rfl (ph_state a s), S4.phi_var hl (2 * b) F'.C3 a0 a1 s (M := 1) fun x => by simp]
  gs := fun a μ ap a0 hμ h H hh => by
    set J := Jc (nphi l (2 * b)) with hJ
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, F'⟩ := facts_crit (nphi_law hl) (lieb_phi hl (2 * b)) (fin_phi hl (2 * b)) (bdd_phi hl (2 * b))
    have C3 : Mono4 (GJ (nphi l (2 * b)) J) := F'.C3
    have J0 : 0 < J := Jc_pos (nphi_law hl) (lieb_phi hl (2 * b)) (fin_phi hl (2 * b)) (bdd_phi hl (2 * b))
    have s := fun n => state_crit hl b (hμ n)
    obtain ⟨t₀, p, Sig, Tr⟩ := phi_small hl (2 * b)
    have T : Phi4.Triv (fun _ => l) (fun _ => 2 * b) a (fun _ => 0) fun _ => J := (Tr a0 (Eventually.of_forall fun n => ⟨ap n, le_rfl, by simpa using p.le⟩)).2
    refine (Phi4.phi_gauss T (Eventually.of_forall fun n => ph_state (a n) (s n)) hh 1).congr' ?_
    filter_upwards [a0.eventually_le_const one_pos] with n h1
    have e1 := Phi4.S_eq (ap n) h1 le_rfl (ph_state (a n) (s n))
    have v1 := S4.phi_var hl (2 * b) C3 (ap n) h1 (s n) (h := 1) (M := 1) fun x => by simp
    have vf := S4.phi_var hl (2 * b) C3 (ap n) h1 (s n) (hh n)
    have c : 0 < a n ^ 6 * (J : ℝ) := by have := ap n; have : (0 : ℝ) < J := J0; positivity
    have S : unitS J (a n) (μ n) = Phi4.Sr l (2 * b) J 0 (a n) := by
      unfold unitS
      rw [S4.phi_S hl (2 * b) (ap n) h1 le_rfl (ph_state (a n) (s n)), S4.sq_unit]
    congr 1
    · refine integral_congr_ae ((Phi4.good_ae (ap n) h1 le_rfl (ph_state (a n) (s n))).mono fun σ g => ?_)
      have : Phi4.Phi J (a n) (h n) σ = a n ^ 3 * √J * ∑' x : Site, conf (fun i => a n * x i) ^ 3 * h n x * σ x := by
        unfold Phi4.Phi
        rw [ite_eq_left g]; exact ww_sum J (a n) (h n) σ
      dsimp only
      rw [← this, S, one_mul, mul_comm Complex.I]
    · rw [vf, ← e1, v1, mul_div_mul_left _ _ c.ne', one_pow, mul_one]

lemma off_phi {K : ℝ → ℝ → ℝ → Site → Site → ℝ} {i : ℝ → ℝ × ℝ} (hi : ∀ t, 0 ≤ t → 0 ≤ i t ∧ (i t).1 + (i t).2 = t)
    (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (i t) a x y) : Off (phiSpin l b) (nphi l (2 * b)) K := fun a t a0 ha t0 H μ σ hμ hσ ts =>
  S4.phi_off hl (2 * b) (t := fun n => i (t n)) ha a0 (fun n => (hi _ (t0 n)).1) H (fun n => state_crit hl b (hμ n))
    (fun n => (phi_stateK hl fun x y => hK _ (t n) (a n) x y (t0 n)).1 (hσ n)) (ts.congr fun n => by rw [(hi _ (t0 n)).2]; rfl)

theorem off_site : Off (phiSpin l b) (nphi l (2 * b)) siteK :=
  off_phi hl b (i := fun t => (0, t)) (fun t ht => ⟨⟨le_rfl, ht⟩, zero_add t⟩) fun J t a x y _ => siteK_cp J t a x y

theorem off_bond : Off (phiSpin l b) (nphi l (2 * b)) bondK :=
  off_phi hl b (i := fun t => (t, 0)) (fun _ ht => ⟨⟨ht, le_rfl⟩, add_zero _⟩) fun J _ a x y ht => bondK_cp J ht a x y

end phi
end RealTime.Gap
