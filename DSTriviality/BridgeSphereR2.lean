module

public import DSTriviality.StatementSphereR2
public import DSTriviality.BridgeSphereR

/-!
# The sphere: several averages at once, and bounds for all offsets together, the statements of `StatementSphereR2.lean`
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace FlatTriviality

open DSTriviality DSTriviality.Current DSTriviality.Flat DSTriviality.GS DSTriviality.Tune DSTriviality.S4
open Spin (Om Om_pos)

/-! ### What does not depend on the model -/

/-- The sums in the averages converge for almost every field. -/
def SumAe (a : ℝ) (σ : ProbabilityMeasure (Site → ℝ)) : Prop := ∀ᵐ φ ∂(σ : Measure (Site → ℝ)), Summable fun x : Z4 => cf a x ^ 3 * |φ x|

lemma sphT_comb {k : ℕ} (c : Fin k → ℝ) (h : Fin k → C(S4, ℝ)) {a : ℝ} {φ : Site → ℝ} (s : Summable fun x : Z4 => cf a x ^ 3 * |φ x|) (μ : ProbabilityMeasure (Site → ℝ)) :
    sphT μ a (comb c h) φ = ∑ i, c i * sphT μ a (h i) φ := by
  simp only [sphT_ser]
  refine comb_ser c h _ _ fun i => ?_
  obtain ⟨B, B0, hB⟩ := h_bd (h i)
  refine Summable.of_norm_bounded (s.mul_left (1 / √(NS μ a) * B)) fun x => ?_
  have p := pow_pos (cf_pos a x) 3
  have q : 0 ≤ 1 / √(NS μ a) := by positivity
  unfold WS
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg q, abs_of_pos p]
  calc _ = 1 / √(NS μ a) * |h i (stereo fun j => a * x j)| * (cf a x ^ 3 * |φ x|) := by ring
    _ ≤ _ := by gcongr; exact hB _

/-- The variance is one for the average over the whole sphere. -/
lemma var_one {k : ℕ} {a : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {h : Fin k → C(S4, ℝ)} {ν : ProbabilityMeasure (Fin k → ℝ)} (L : ToLawS a σ σ h ν) (sm : ∀ᶠ n in atTop, SumAe (a n) (σ n))
    (N : ∀ F : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ φ, F (sphField (a n) 1 φ / √(∫ ψ, sphField (a n) 1 ψ ^ 2 ∂(σ n : Measure (Site → ℝ)))) ∂(σ n : Measure (Site → ℝ))) atTop
      (𝓝 (∫ x, F x ∂gaussianReal 0 1))) {c : Fin k → ℝ} (hc : ∀ p, ∑ i, c i * h i p = 1) : (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 1 := by
  have mc : Measurable fun x : Fin k → ℝ => ∑ i, c i * x i := by fun_prop
  have : IsProbabilityMeasure ((ν : Measure (Fin k → ℝ)).map fun x => ∑ i, c i * x i) := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map mc.aemeasurable F.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique ?_ (N F)
  let E : BoundedContinuousFunction (Fin k → ℝ) ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ((F (∑ i, c i * x i) : ℝ) : ℂ)) (by fun_prop) ‖F‖
    fun x => by rw [Complex.norm_real]; exact F.norm_coe_le_norm _
  have l := (Complex.continuous_re.tendsto _).comp (L E)
  have e : ∀ (m : Measure (Fin k → ℝ)), (∫ x, E x ∂m).re = ∫ x, F (∑ i, c i * x i) ∂m := fun m => by
    change (∫ x, ((F (∑ i, c i * x i) : ℝ) : ℂ) ∂m).re = _
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [sm] with n hn
  have o : comb c h = 1 := by ext p; exact hc p
  change (∫ φ, ((F (∑ i, c i * sphT (σ n) (a n) (h i) φ) : ℝ) : ℂ) ∂(σ n : Measure (Site → ℝ))).re = _
  rw [integral_complex_ofReal, Complex.ofReal_re]
  refine integral_congr_ae (hn.mono fun φ s => ?_)
  dsimp only
  rw [← sphT_comb c h s, o]; rfl

variable {ρ : Measure ℝ} {K : ℝ → ℝ → ℝ → Site → Site → ℝ}

/-- `RegVec` from Gaussian limits, existence of limits, and the case of one function. -/
lemma vec_of (S : SphereReg ρ K) (sm : ∀ J, Critical ρ J → ∀ {Sig a t μ σ}, a ≤ 1 → Reg ρ K Sig J a t μ σ → SumAe a σ)
    (H : ∀ J, Critical ρ J → ∀ (Sig : ℝ) (a t : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)), Tendsto a atTop (𝓝 0) → (∀ n, Reg ρ K Sig J (a n) (t n) (μ n) (σ n)) →
      ∀ (k : ℕ) (h : Fin k → C(S4, ℝ)), (∃ (s : ℕ → ℕ) (ν : ProbabilityMeasure (Fin k → ℝ)), StrictMono s ∧ ToLawS (fun n => a (s n)) (fun n => σ (s n)) (fun n => σ (s n)) h ν) ∧
        ∀ ν : ProbabilityMeasure (Fin k → ℝ), ToLawS a σ σ h ν → ∀ c : Fin k → ℝ, ∃ v : ℝ≥0, (ν : Measure (Fin k → ℝ)).map (fun x => ∑ i, c i * x i) = gaussianReal 0 v) : RegVec ρ K :=
  fun J hJ Sig a t μ σ ha R k h => ⟨(H J hJ Sig a t μ σ ha R k h).1, fun s ν hs L c =>
    have ha' := ha.comp hs
    ⟨(H J hJ Sig _ (fun n => t (s n)) _ _ ha' (fun n => R (s n)) k h).2 ν L c, fun hc => var_one L ((ha'.eventually_le_const one_pos).mono fun n h1 => sm J hJ h1 (R (s n)))
      ((S J hJ _ (fun n => t (s n)) (fun n => (R _).pos) ha' (fun n => (R _).offset) _ _ (fun n => (R _).flat) (fun n => (R _).state) Sig fun n => (R _).resp).2 1 (fun _ => zero_le_one)
        ⟨stereo 0, one_ne_zero⟩) hc⟩⟩

/-- A property that holds along all sequences holds for all small `a`. -/
lemma unif_of {P : ℝ → ℝ → ProbabilityMeasure (Site → ℝ) → Prop} {Sig J : ℝ}
    (H : ∀ (a t : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)), Tendsto a atTop (𝓝 0) → (∀ n, Reg ρ K Sig J (a n) (t n) (μ n) (σ n)) → ∃ n, P (a n) (t n) (σ n)) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a t μ σ, a ≤ a₀ → Reg ρ K Sig J a t μ σ → P a t σ := by
  by_contra! hc
  choose a t μ σ h1 R h2 using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨n, hn⟩ := H a t μ σ (squeeze_zero (fun n => (R n).pos.le) h1 tendsto_one_div_add_atTop_nhds_zero_nat) R
  exact h2 n hn

/-- `RegUnif` from the case of sequences. -/
lemma unif_all (S : SphereReg ρ K)
    (H : ∀ J, Critical ρ J → ∀ (Sig : ℝ) (a t : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)), Tendsto a atTop (𝓝 0) → (∀ n, Reg ρ K Sig J (a n) (t n) (μ n) (σ n)) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ h : C(S4, ℝ), (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 1) → 3 * (∫ φ, sphField (a n) h φ ^ 2 ∂(σ n : Measure (Site → ℝ))) ^ 2 - ∫ φ, sphField (a n) h φ ^ 4 ∂(σ n : Measure (Site → ℝ))
        ≤ ε * (∫ φ, sphField (a n) 1 φ ^ 2 ∂(σ n : Measure (Site → ℝ))) ^ 2) : RegUnif ρ K := fun J hJ Sig ε hε => by
  have A := fun (a t : ℕ → ℝ) (μ σ : ℕ → ProbabilityMeasure (Site → ℝ)) (ha : Tendsto a atTop (𝓝 0)) (R : ∀ n, Reg ρ K Sig J (a n) (t n) (μ n) (σ n)) =>
    S J hJ a t (fun n => (R n).pos) ha (fun n => (R n).offset) μ σ (fun n => (R n).flat) (fun n => (R n).state) Sig fun n => (R n).resp
  refine ⟨unif_of fun a t μ σ ha R => ?_, fun h h0 hp F => unif_of (P := fun a t σ => |∫ φ, F (sphField a h φ / √(∫ ψ, sphField a h ψ ^ 2 ∂(σ : Measure (Site → ℝ)))) ∂(σ : Measure (Site → ℝ))
    - ∫ x, F x ∂gaussianReal 0 1| ≤ ε) fun a t μ σ ha R => ?_⟩
  · exact (((A a t μ σ ha R).1.eventually_le_const hε).and (H J hJ Sig a t μ σ ha R ε hε)).exists
  · obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 ((A a t μ σ ha R).2 h h0 hp F)) ε hε).exists
    exact ⟨n, by rw [← Real.dist_eq]; exact hn.le⟩

/-- The step from `W/S² ≤ ε` to the plain fourth cumulant. -/
lemma cum_scale {q v m s w ε : ℝ} (q0 : 0 < q) (s0 : 0 < q ^ 2 * s) (h : 3 * (q ^ 2 * v) ^ 2 - q ^ 4 * m ≤ 1 ^ 4 * w) (hw : w / (q ^ 2 * s) ^ 2 ≤ ε) : 3 * v ^ 2 - m ≤ ε * s ^ 2 := by
  rw [div_le_iff₀ (by positivity)] at hw
  have q4 : 0 < q ^ 4 := by positivity
  refine le_of_mul_le_mul_left ?_ q4
  linarith [show q ^ 4 * (3 * v ^ 2 - m) = 3 * (q ^ 2 * v) ^ 2 - q ^ 4 * m by ring, show q ^ 4 * (ε * s ^ 2) = ε * (q ^ 2 * s) ^ 2 by ring]

/-! ### Ising spins -/

lemma conf_sum {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (τ : Conf) : Summable fun x : Z4 => cf a x ^ 3 * |inc τ x| :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (pow_pos (cf_pos a x) 3).le (abs_nonneg _)) (fun x => mul_le_of_le_one_right (pow_pos (cf_pos a x) 3).le (abs_le.2 (τ x).2)) (cf_sum ha h1)

theorem ising_parts : RegVec isingSpin bondK ∧ RegUnif isingSpin bondK := by
  have key : ∀ J, Critical isingSpin J → ∀ {Sig a t : ℝ} {μ σ : ProbabilityMeasure (Site → ℝ)}, Reg isingSpin bondK Sig J a t μ σ →
      ∃ σ' : ProbabilityMeasure Conf, (σ : Measure (Site → ℝ)) = (σ' : Measure Conf).map inc ∧ IsState (Jc (Spin.ising 1)) t a σ' ∧ (a ≤ 1 → IsingR Sig.toNNReal a t) := fun J hJ Sig a t μ σ R => by
    obtain rfl := (crit_iff (Spin.ising_law 1) lieb_ising fin_ising bdd_ising J).1 hJ
    obtain ⟨μ', s, e⟩ := ising_state (J := Jc (Spin.ising 1)) R.flat
    obtain ⟨σ', s', e'⟩ := ising_stateK (J := Jc (Spin.ising 1)) (t := t) (a := a) (fun x y => by rw [bondK_cp _ R.offset, cp_bond]) R.state
    exact ⟨σ', e', s', fun h1 => isingR_of R.pos h1 R.offset s e s' e' R.resp⟩
  have J0 : 0 < Jc (Spin.ising 1) := Jc_pos (Spin.ising_law 1) lieb_ising fin_ising bdd_ising
  refine ⟨vec_of sphere_reg_ising (fun J hJ Sig a t μ σ h1 R => ?_) fun J hJ Sig a t μ σ ha R k h => ?_, unif_all sphere_reg_ising fun J hJ Sig a t μ σ ha R ε hε => ?_⟩
  · obtain ⟨σ', e', -, -⟩ := key J hJ R
    unfold SumAe
    rw [e', inc_emb.measurableEmbedding.ae_map_iff]
    exact ae_of_all _ fun τ => conf_sum R.pos h1 τ
  all_goals
    choose σ' e' s' r using fun n => key J hJ (R n)
    have a1 := ha.eventually_le_const one_pos
    have T := ising_sphere_R ha (a1.mono fun n h => r n h)
  · choose H hH using fun i => lat_bd (h i)
    have hh : ∀ i n x, |(fun i n => lat (a n) (h i)) i n x| ≤ ∑ j, |H j| := fun i n x => ((hH i _ _).trans (le_abs_self _)).trans (single_le_sum (f := fun j => |H j|) (fun _ _ => abs_nonneg _) (mem_univ i))
    have tr : ∀ᶠ n in atTop, ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ, ∫ τ, F (Current.vec a t (fun _ => Jc (Spin.ising 1)) (fun i n => lat (a n) (h i)) n τ) ∂(σ' n : Measure Conf)
        = ∫ φ, F (fun i => sphT (σ n) (a n) (h i) φ) ∂(σ n : Measure (Site → ℝ)) := by
      filter_upwards [a1] with n h1 F
      rw [e' n, inc_emb.measurableEmbedding.integral_map]
      refine integral_congr_ae (ae_of_all _ fun τ => congrArg F (funext fun i => ?_))
      unfold Current.vec sphT
      rw [ising_field, S4.ising_S (R n).pos h1 (R n).offset (s' n), S4.cancel J0 (R n).pos, e' n, inc_emb.measurableEmbedding.integral_map]
    constructor
    · obtain ⟨φ, hφ, ν, L⟩ := ising_tight T (Eventually.of_forall s') hh (ns := id) tendsto_id
      exact ⟨φ, ν, hφ, fun F => (L F).congr' ((hφ.tendsto_atTop.eventually tr).mono fun m hm => hm F)⟩
    · exact fun ν L c => ising_vec T (Eventually.of_forall s') hh (ns := id) tendsto_id (fun F => (L F).congr' (tr.mono fun m hm => (hm F).symm)) c
  · filter_upwards [T.ev, T.lim.eventually_le_const hε] with n ⟨p, h1, p0, _, w⟩ lw h h0 hp
    have q0 : 0 < a n ^ 3 * √(Jc (Spin.ising 1) : ℝ) := mul_pos (pow_pos p 3) (Real.sqrt_pos.2 J0)
    have S := S_pos p h1 p0 J0
    rw [S4.ising_S p h1 p0 (s' n)] at S lw
    have c := cum_le p h1 p0 (s' n) (h := lat (a n) h) (H := 1) (fun x => h0 _) (fun x => hp _) w
    simp only [ising_field, mul_pow _ (sphField _ _ _), integral_const_mul] at c
    rw [e' n]
    simp only [inc_emb.measurableEmbedding.integral_map]
    refine cum_scale q0 S ?_ lw
    refine le_trans (le_of_eq ?_) c
    ring

/-! ### The `φ⁴` models -/

lemma phi_parts {l : ℝ} (hl : 0 < l) (m : ℝ) (b : Bool) (hK : ∀ (J : ℝ≥0) t a x y, 0 ≤ t → K J a (2 - t) x y = cp J (dr b t) a x y) : RegVec (phiSpin l m) K ∧ RegUnif (phiSpin l m) K := by
  have key : ∀ J, Critical (phiSpin l m) J → ∀ {Sig a t : ℝ} {μ σ : ProbabilityMeasure (Site → ℝ)}, Reg (phiSpin l m) K Sig J a t μ σ →
      Phi4.IsState l (2 * m) (Jc (GS.nphi l (2 * m))) (dr b t) a σ ∧ (a ≤ 1 → PhiR Sig.toNNReal l (2 * m) a (dr b t)) := fun J hJ Sig a t μ σ R => by
    obtain rfl := (crit_phi_eq hl m J).1 hJ
    have J0 : 0 < Jc (GS.nphi l (2 * m)) := Jc_pos (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)
    have s : Phi4.IsState l (2 * m) (Jc (GS.nphi l (2 * m))) 0 1 μ := by
      have := state_phi hl m (J := Jc (GS.nphi l (2 * m))) (by exact_mod_cast J0) R.flat
      rwa [Real.toNNReal_coe] at this
    have s' : Phi4.IsState l (2 * m) (Jc (GS.nphi l (2 * m))) (dr b t) a σ := (phi_stateK hl fun x y => hK _ t a x y R.offset).1 R.state
    exact ⟨s', fun h1 => phiR_of hl R.pos h1 (dr_nonneg b R.offset) s s' R.resp⟩
  have J0 : 0 < Jc (GS.nphi l (2 * m)) := Jc_pos (GS.nphi_law hl) (lieb_phi hl _) (fin_phi hl _) (bdd_phi hl _)
  have G := sphere_reg_phi hl m b hK
  refine ⟨vec_of G (fun J hJ Sig a t μ σ h1 R => ?_) fun J hJ Sig a t μ σ ha R k h => ?_, unif_all G fun J hJ Sig a t μ σ ha R ε hε => ?_⟩
  · exact (Phi4.good_ae R.pos h1 (dr_nonneg b R.offset) (key J hJ R).1).mono fun φ g => by simp only [cf_Om]; exact g
  all_goals
    have s' := fun n => (key J hJ (R n)).1
    have a1 := ha.eventually_le_const one_pos
    have d0 := fun n => dr_nonneg b (R n).offset
    have r : ∀ᶠ n in atTop, PhiR Sig.toNNReal l (2 * m) (a n) (dr b (t n)) := a1.mono fun n h => (key J hJ (R n)).2 h
    have T : Phi4.Triv (fun _ => l) (fun _ => 2 * m) a (fun n => dr b (t n)) fun _ => Jc (GS.nphi l (2 * m)) := by
      cases b
      · exact site_sphere_R hl ha r
      · exact bond_sphere_R hl ha r
  · choose H hH using fun i => lat_bd (h i)
    have hh : ∀ i n x, |(fun i n => lat (a n) (h i)) i n x| ≤ ∑ j, |H j| := fun i n x => ((hH i _ _).trans (le_abs_self _)).trans (single_le_sum (f := fun j => |H j|) (fun _ _ => abs_nonneg _) (mem_univ i))
    have tr : ∀ᶠ n in atTop, ∀ F : BoundedContinuousFunction (Fin k → ℝ) ℂ,
        ∫ τ, F (Phi4.vec (fun _ => l) (fun _ => 2 * m) a (fun n => dr b (t n)) (fun _ => Jc (GS.nphi l (2 * m))) (fun i n => lat (a n) (h i)) n τ) ∂(σ n : Measure Phi4.Cfg)
        = ∫ φ, F (fun i => sphT (σ n) (a n) (h i) φ) ∂(σ n : Measure (Site → ℝ)) := by
      filter_upwards [a1] with n h1 F
      refine integral_congr_ae ((ae_all_iff.2 fun i => S4.phi_field' (R n).pos h1 (d0 n) (s' n) (h i)).mono fun τ f => congrArg F (funext fun i => ?_))
      unfold Phi4.vec sphT
      rw [f i, S4.phi_S hl (2 * m) (R n).pos h1 (d0 n) (s' n), S4.cancel J0 (R n).pos]
    constructor
    · obtain ⟨φ, hφ, ν, L⟩ := Phi4.phi_tight T (Eventually.of_forall s') hh (ns := id) tendsto_id
      exact ⟨φ, ν, hφ, fun F => (L F).congr' ((hφ.tendsto_atTop.eventually tr).mono fun m hm => hm F)⟩
    · exact fun ν L c => Phi4.phi_vec T (Eventually.of_forall s') hh (ns := id) tendsto_id (fun F => (L F).congr' (tr.mono fun m hm => (hm F).symm)) c
  · filter_upwards [T.ev, T.lim.eventually_le_const hε] with n ⟨p, h1, p0, _, w⟩ lw h h0 hp
    have q0 : 0 < a n ^ 3 * √(Jc (GS.nphi l (2 * m)) : ℝ) := mul_pos (pow_pos p 3) (Real.sqrt_pos.2 J0)
    have S := Phi4.S_pos (mu := 2 * m) hl p h1 p0 J0
    rw [S4.phi_S hl (2 * m) p h1 p0 (s' n)] at S lw
    have c := Phi4.cum_le p h1 p0 (s' n) (h := lat (a n) h) (H := 1) (fun x => h0 _) (fun x => hp _) w
    have f := S4.phi_field' p h1 p0 (s' n) h
    have v : ∀ i : ℕ, ∫ τ, Phi4.Phi (Jc (GS.nphi l (2 * m))) (a n) (lat (a n) h) τ ^ i ∂(σ n : Measure Phi4.Cfg)
        = (a n ^ 3 * √(Jc (GS.nphi l (2 * m)) : ℝ)) ^ i * ∫ τ, sphField (a n) h τ ^ i ∂(σ n : Measure Phi4.Cfg) := fun i => by
      rw [← integral_const_mul]
      exact integral_congr_ae (f.mono fun φ k => by simp only [k, mul_pow])
    rw [v, v] at c
    exact cum_scale q0 S c lw

/-- **Several averages at once**, from (R) alone. -/
theorem reg_vec_ising : RegVec isingSpin bondK := ising_parts.1
theorem reg_vec_site {l : ℝ} (hl : 0 < l) (b : ℝ) : RegVec (phiSpin l b) siteK := (phi_parts hl b false fun J t a x y _ => siteK_cp J t a x y).1
theorem reg_vec_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : RegVec (phiSpin l b) bondK := (phi_parts hl b true fun J _ a x y ht => bondK_cp J ht a x y).1

/-- **Bounds for all offsets with (R) together.** -/
theorem reg_unif_ising : RegUnif isingSpin bondK := ising_parts.2
theorem reg_unif_site {l : ℝ} (hl : 0 < l) (b : ℝ) : RegUnif (phiSpin l b) siteK := (phi_parts hl b false fun J t a x y _ => siteK_cp J t a x y).2
theorem reg_unif_bond {l : ℝ} (hl : 0 < l) (b : ℝ) : RegUnif (phiSpin l b) bondK := (phi_parts hl b true fun J _ a x y ht => bondK_cp J ht a x y).2

end FlatTriviality
