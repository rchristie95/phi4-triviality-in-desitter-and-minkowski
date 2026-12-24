module

public import DSTriviality.StatementSphereR3
public import DSTriviality.BridgeSphereR2
public import DSTriviality.UnifAll

/-!
# The sphere: all critical `φ⁴` models at once, the statements of `StatementSphereR3.lean`
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS DSTriviality.Tune DSTriviality.S4
open Spin (Om Om_pos)

section seq
variable {K : ℝ → ℝ → ℝ → Site → Site → ℝ} (bb : Bool) (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (dr bb t) a x y)
include hK

lemma jpos {l m : ℝ} (hl : 0 < l) : 0 < Jc (GS.nphi l (2 * m)) := Jc_pos (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)

/-- A model with (R) in the terms of the other files. -/
lemma key {Sig l b J a t : ℝ} {μ σ : ProbabilityMeasure (Site → ℝ)} (R : RegPhi K Sig l b J a t μ σ) :
    Phi4.IsState l (2 * b) (Jc (GS.nphi l (2 * b))) (dr bb t) a σ ∧ (a ≤ 1 → PhiR Sig.toNNReal l (2 * b) a (dr bb t)) := by
  obtain ⟨hl, hJ, R⟩ := R
  obtain rfl := (crit_phi_eq hl b J).1 hJ
  have J0 := jpos bb hK (m := b) hl
  have s : Phi4.IsState l (2 * b) (Jc (GS.nphi l (2 * b))) 0 1 μ := by
    have := state_phi hl b (J := Jc (GS.nphi l (2 * b))) (by exact_mod_cast J0) R.flat
    rwa [Real.toNNReal_coe] at this
  have s' : Phi4.IsState l (2 * b) (Jc (GS.nphi l (2 * b))) (dr bb t) a σ := (phi_stateK hl fun x y => hK _ t a x y R.offset).1 R.state
  exact ⟨s', fun h1 => phiR_of hl R.pos h1 (dr_nonneg bb R.offset) s s' R.resp⟩

variable {Sig : ℝ} {l b J a t : ℕ → ℝ} {μ σ : ℕ → ProbabilityMeasure (Site → ℝ)} (ha : Tendsto a atTop (𝓝 0)) (R : ∀ n, RegPhi K Sig (l n) (b n) (J n) (a n) (t n) (μ n) (σ n))
include ha R

lemma R_ev : ∀ᶠ n in atTop, PhiR Sig.toNNReal (l n) (2 * b n) (a n) (dr bb (t n)) := (ha.eventually_le_const one_pos).mono fun n h => (key bb hK (R n)).2 h

lemma triv_seq : Phi4.Triv l (fun n => 2 * b n) a (fun n => dr bb (t n)) fun n => Jc (GS.nphi (l n) (2 * b n)) := by
  have r := R_ev bb hK ha R
  cases bb
  · exact site_all (fun n => (R n).lpos) ha r
  · exact bond_all (fun n => (R n).lpos) ha r

lemma gauss_seq {h : C(S4, ℝ)} (h0 : ∀ p, 0 ≤ h p) (hp : ∃ p, h p ≠ 0) (F : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ φ, F (sphField (a n) h φ / √(∫ ψ, sphField (a n) h ψ ^ 2 ∂(σ n : Measure (Site → ℝ)))) ∂(σ n : Measure (Site → ℝ))) atTop (𝓝 (∫ x, F x ∂gaussianReal 0 1)) := by
  have T := triv_seq bb hK ha R
  have s' := fun n => (key bb hK (R n)).1
  have d0 := fun n => dr_nonneg bb (R n).reg.offset
  obtain ⟨C₁, c₂, c₄, P, c₀, c₅, c₆, h1, h2, h4, h6, G⟩ := facts_phi_unif
  have I : ∀ᶠ n in atTop, Phi4.PhiInp0 C₁ c₂ c₄ P c₀ c₅ c₆ Sig.toNNReal (l n) (2 * b n) (a n) (Jc (GS.nphi (l n) (2 * b n))) (dr bb (t n)) :=
    (R_ev bb hK ha R).mono fun n h => by
      have g := G (R n).lpos (2 * b n)
      exact ⟨(R n).lpos, h.1, h.2.1, g.C1, g.C1', g.C2, g.C3, g.C4, g.crit, h.2.2⟩
  obtain ⟨H, hH⟩ := lat_bd h
  obtain ⟨δ, δ0, r, r0, z, low⟩ := ball_low h0 hp
  refine (Phi4.phi_b h2 h4 ha T I (Eventually.of_forall s') (h := fun n => lat (a n) h) (fun n x => h0 _) (fun n x => (le_abs_self _).trans (hH _ _)) δ0 r0 (fun n => low (a n)) F).congr' ?_
  filter_upwards [ha.eventually_le_const one_pos] with n h1
  set J := Jc (GS.nphi (l n) (2 * b n))
  have f := S4.phi_field' (R n).reg.pos h1 (d0 n) (s' n) h
  have v : ∫ τ, Phi4.Phi J (a n) (lat (a n) h) τ ^ 2 ∂(σ n : Measure Phi4.Cfg) = (a n ^ 3 * √J) ^ 2 * ∫ τ, sphField (a n) h τ ^ 2 ∂(σ n : Measure Phi4.Cfg) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (f.mono fun φ k => (congrArg (· ^ 2) k).trans (mul_pow _ _ _))
  refine integral_congr_ae (f.mono fun φ k => ?_)
  exact congrArg F ((congrArg₂ (fun x y => x / √y) k v).trans (S4.cancel (jpos bb hK (R n).lpos) (R n).reg.pos _ _))

lemma vec_seq (k : ℕ) (h : Fin k → C(S4, ℝ)) : (∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ToLawS (fun n => a (s n)) (fun n => σ (s n)) (fun n => σ (s n)) h ν) ∧
    ∀ ν : ProbabilityMeasure (Fin k → ℝ), ToLawS a σ σ h ν → ∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v := by
  have T := triv_seq bb hK ha R
  have s' := fun n => (key bb hK (R n)).1
  have d0 := fun n => dr_nonneg bb (R n).reg.offset
  choose H hH using fun i => lat_bd (h i)
  have hh : ∀ i n x, |(fun i n => lat (a n) (h i)) i n x| ≤ ∑ j, |H j| := fun i n x => ((hH i _ _).trans (le_abs_self _)).trans (single_le_sum (f := fun j => |H j|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have tr : ∀ᶠ n in atTop, ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
      ∫ τ, F (Phi4.vec l (fun n => 2 * b n) a (fun n => dr bb (t n)) (fun n => Jc (GS.nphi (l n) (2 * b n))) (fun i n => lat (a n) (h i)) n τ) ∂(σ n : Measure Phi4.Cfg)
      = ∫ φ, F (fun i => sphT (σ n) (a n) (h i) φ) ∂(σ n : Measure (Site → ℝ)) := by
    filter_upwards [ha.eventually_le_const one_pos] with n h1 F
    refine integral_congr_ae ((ae_all_iff.2 fun i => S4.phi_field' (R n).reg.pos h1 (d0 n) (s' n) (h i)).mono fun τ f => congrArg F (funext fun i => ?_))
    unfold Phi4.vec sphT
    rw [f i, S4.phi_S (R n).lpos (2 * b n) (R n).reg.pos h1 (d0 n) (s' n), S4.cancel (jpos bb hK (R n).lpos) (R n).reg.pos]
  constructor
  · obtain ⟨φ, hφ, ν, L⟩ := Phi4.phi_tight T (Eventually.of_forall s') hh (ns := id) tendsto_id
    exact ⟨φ, ν, hφ, fun F => (L F).congr' ((hφ.tendsto_atTop.eventually tr).mono fun m hm => hm F)⟩
  · exact fun ν L c => Phi4.phi_vec T (Eventually.of_forall s') hh (ns := id) tendsto_id (fun F => (L F).congr' (tr.mono fun m hm => (hm F).symm)) c

lemma cum_seq {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 1) →
    3 * (∫ φ, sphField (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) ^ 2 - ∫ φ, sphField (a n) h φ ^ 4 ∂(σ n : Measure (Site → ℝ)) ≤ ε * (∫ φ, sphField (a n) 1 φ ^ 2 ∂(σ n : Measure (Site → ℝ))) ^ 2 := by
  have T := triv_seq bb hK ha R
  have s' := fun n => (key bb hK (R n)).1
  filter_upwards [T.ev, T.lim.eventually_le_const hε] with n ⟨p, h1, p0, _, w⟩ lw h h0 hp
  have J0 := jpos bb hK (m := b n) (R n).lpos
  have q0 : 0 < a n ^ 3 * √(Jc (GS.nphi (l n) (2 * b n)) : ℝ) := mul_pos (pow_pos p 3) (Real.sqrt_pos.2 J0)
  have S := Phi4.S_pos (mu := 2 * b n) (R n).lpos p h1 p0 J0
  rw [S4.phi_S (R n).lpos (2 * b n) p h1 p0 (s' n)] at S lw
  have c := Phi4.cum_le p h1 p0 (s' n) (h := lat (a n) h) (H := 1) (fun x => h0 _) (fun x => hp _) w
  have f := S4.phi_field' p h1 p0 (s' n) h
  have v : ∀ i : ℕ, ∫ τ, Phi4.Phi (Jc (GS.nphi (l n) (2 * b n))) (a n) (lat (a n) h) τ ^ i ∂(σ n : Measure Phi4.Cfg)
      = (a n ^ 3 * √(Jc (GS.nphi (l n) (2 * b n)) : ℝ)) ^ i * ∫ τ, sphField (a n) h τ ^ i ∂(σ n : Measure Phi4.Cfg) := fun i => by
    rw [← integral_const_mul]
    exact integral_congr_ae (f.mono fun φ k => by simp only [k, mul_pow])
  rw [v, v] at c
  exact cum_scale q0 S c lw

end seq

section main
variable {K : ℝ → ℝ → ℝ → Site → Site → ℝ}

/-- A property that holds along all sequences holds for all small `a`. -/
lemma unif_phi {P : ℝ → ℝ → ProbabilityMeasure (Site → ℝ) → Prop} {Sig : ℝ}
    (H : ∀ (l b J a t : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)), Tendsto a atTop (𝓝 0) → (∀ n, RegPhi K Sig (l n) (b n) (J n) (a n) (t n) (μ n) (σ n)) → ∃ n, P (a n) (t n) (σ n)) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ l b J a t μ σ, a ≤ a₀ → RegPhi K Sig l b J a t μ σ → P a t σ := by
  by_contra! hc
  choose l b J a t μ σ h1 R h2 using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨n, hn⟩ := H l b J a t μ σ (squeeze_zero (fun n => (R n).reg.pos.le) h1 tendsto_one_div_add_atTop_nhds_zero_nat) R
  exact h2 n hn

variable (bb : Bool) (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (dr bb t) a x y)
include hK

lemma all_gauss : AllGauss K := fun _ _ _ _ _ _ _ _ ha R _ h0 hp F => gauss_seq bb hK ha R h0 hp F

lemma all_vec : AllVec K := fun Sig l b J a t μ σ ha R k h => ⟨(vec_seq bb hK ha R k h).1, fun s ν hs L c => by
  have ha' := ha.comp hs
  have R' := fun n => R (s n)
  refine ⟨(vec_seq bb hK ha' R' k h).2 ν L c, fun hc => var_one L ((ha'.eventually_le_const one_pos).mono fun n h1 => ?_) (fun F => gauss_seq bb hK ha' R' (h := 1) (fun _ => zero_le_one) ⟨stereo 0, one_ne_zero⟩ F) hc⟩
  exact (Phi4.good_ae (R' n).reg.pos h1 (dr_nonneg bb (R' n).reg.offset) (key bb hK (R' n)).1).mono fun φ g => by simp only [cf_Om]; exact g⟩

lemma all_unif' : AllUnif K := fun Sig ε hε => by
  refine ⟨unif_phi (P := fun a _ σ => ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 1) → 3 * (∫ φ, sphField a h φ ^ 2 ∂(σ : Measure (Site → ℝ))) ^ 2 - ∫ φ, sphField a h φ ^ 4 ∂(σ : Measure (Site → ℝ))
    ≤ ε * (∫ φ, sphField a 1 φ ^ 2 ∂(σ : Measure (Site → ℝ))) ^ 2) fun l b J a t μ σ ha R => (cum_seq bb hK ha R hε).exists, fun h h0 hp F => ?_⟩
  refine unif_phi (P := fun a _ σ => |∫ φ, F (sphField a h φ / √(∫ ψ, sphField a h ψ ^ 2 ∂(σ : Measure (Site → ℝ)))) ∂(σ : Measure (Site → ℝ)) - ∫ x, F x ∂gaussianReal 0 1| ≤ ε) fun l b J a t μ σ ha R => ?_
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 (gauss_seq bb hK ha R h0 hp F)) ε hε).exists
  exact ⟨n, by rw [← Real.dist_eq]; exact hn.le⟩

end main

lemma hK_site : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → siteK J a (2 - t) x y = cp J (dr false t) a x y := fun J t a x y _ => siteK_cp J t a x y
lemma hK_bond : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → bondK J a (2 - t) x y = cp J (dr true t) a x y := fun J _ a x y ht => bondK_cp J ht a x y

/-- **Gaussian averages for all critical `φ⁴` laws**, from (R) alone. -/
theorem all_gauss_site : AllGauss siteK := all_gauss false hK_site
theorem all_gauss_bond : AllGauss bondK := all_gauss true hK_bond

/-- **Several averages at once.** -/
theorem all_vec_site : AllVec siteK := all_vec false hK_site
theorem all_vec_bond : AllVec bondK := all_vec true hK_bond

/-- **Bounds for all laws and offsets together.** -/
theorem all_unif_site : AllUnif siteK := all_unif' false hK_site
theorem all_unif_bond : AllUnif bondK := all_unif' true hK_bond

/-- **(R) bounds the offset**, mass in the bonds. -/
theorem all_offset_bond : AllOffset bondK := fun Sig ε hε => by
  obtain ⟨a₁, a0, a1, H⟩ := ta_bond Sig.toNNReal hε
  exact ⟨a₁, a0, fun l b J a t μ σ ha R => H R.lpos ha ((key true hK_bond R).2 (ha.trans a1))⟩

end FlatTriviality
