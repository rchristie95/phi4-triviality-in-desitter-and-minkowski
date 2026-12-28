import FixedCoupling.RgNw1
import FixedCoupling.RgNw2
import DSTriviality.SixPoint
/-!
# Newman's n-point inequality for `φ⁴` spins with equal single-site laws

* `nw_gb ρ J`: the Gibbs law with the single-site law `ρ` and the weight `exp(½ ∑ J_xy φ_x φ_y)`.
* `nw_ising`: Ising spins (`RgNw1`), `J_xy ≥ 0`, zero diagonal.
* `nw_phi`: `φ⁴` spins, as a limit of blocks of Ising spins (Griffiths-Simon). The diagonal of `J` may be positive; it is used in `RgNw4` for site-dependent laws.
-/
open Finset MeasureTheory Filter Topology
open scoped NNReal
local notation "ℝ≥0∞" => ENNReal
namespace Rg
open DSTriviality DSTriviality.GS
open DSTriviality.Spin (Law Tm ev free ising ising_law)
open DSTriviality.PhiFour (pair nsq)
open DSTriviality.Current (sg chi cr cr_ising dl free_ising)

section gibbs
variable {V : Type*} [Fintype V] [DecidableEq V] {ρ : Measure ℝ}

/-- The Gibbs law. -/
noncomputable def nw_gb (ρ : Measure ℝ) (J : Matrix V V ℝ) : Measure (V → ℝ) :=
  (free V ρ).withDensity fun φ => ENNReal.ofReal (Real.exp (pair J φ) / ∫ φ, Real.exp (pair J φ) ∂free V ρ)

omit [DecidableEq V] in
lemma nw_gb_meas (J : Matrix V V ℝ) : Measurable fun φ : V → ℝ => ENNReal.ofReal (Real.exp (pair J φ) / ∫ φ, Real.exp (pair J φ) ∂free V ρ) :=
  ((PhiFour.measurable_pair _).exp.div_const _).ennreal_ofReal

lemma nw_gb_ev (hρ : Law ρ) (J : Matrix V V ℝ) (f : (V → ℝ) → ℝ) : ∫ φ, f φ ∂nw_gb ρ J = ev ρ J f := by
  have p := Spin.Z_pos hρ J
  unfold nw_gb
  rw [integral_withDensity_eq_integral_toReal_smul (nw_gb_meas J) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold Spin.ev
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le p.le), smul_eq_mul]; ring

lemma nw_gb_int (hρ : Law ρ) (J : Matrix V V ℝ) {f : (V → ℝ) → ℝ} (h : Tm nsq f) : Integrable f (nw_gb ρ J) := by
  have p := Spin.Z_pos hρ J
  unfold nw_gb
  rw [integrable_withDensity_iff_integrable_smul' (nw_gb_meas J) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((Spin.ev_int hρ J h).div_const (∫ φ, Real.exp (pair J φ) ∂free V ρ)).congr (ae_of_all _ fun φ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le p.le), smul_eq_mul]; ring

lemma nw_gb_prob (hρ : Law ρ) (J : Matrix V V ℝ) : IsProbabilityMeasure (nw_gb ρ J) := ⟨by
  have p := Spin.Z_pos hρ J
  have i := Tm.int (Spin.nsq_int hρ) (Spin.tm_exp J)
  unfold nw_gb
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (i.div_const _)
    (ae_of_all _ fun s => div_nonneg (Real.exp_pos _).le p.le), integral_div, div_self p.ne', ENNReal.ofReal_one]⟩

lemma nw_tm {n : ℕ} (I : Finset (Fin n)) (p : Fin n → V) : Tm nsq fun φ : V → ℝ => ∏ i ∈ I, φ (p i) := Tm.prod _ fun i => Spin.tm_coord (p i)

lemma nw_gb_all (hρ : Law ρ) (J : Matrix V V ℝ) : nw_Int (nw_gb ρ J) fun (x : V) φ => φ x := fun _ p => nw_gb_int hρ J (nw_tm univ p)

/-- Griffiths' first inequality for products. -/
theorem nw_ev_pos (hρ : Law ρ) {J : Matrix V V ℝ} (h0 : ∀ x y, 0 ≤ J x y) {n : ℕ} (I : Finset (Fin n)) (p : Fin n → V) : 0 ≤ ev ρ J fun φ => ∏ i ∈ I, φ (p i) := by
  have := hρ.fin
  refine div_nonneg ?_ (Spin.Z_pos hρ J).le
  refine Spin.moments_exp_nonneg PhiFour.nsq_nonneg (Spin.nsq_int hρ) Spin.tm_coord (fun a => ?_) (q := fun X => ∏ i ∈ I, X (p i)) (p := pair J)
    ⟨∏ i ∈ I, MvPolynomial.X (p i), fun x => by rw [MvPolynomial.eval₂_prod]; simp⟩ (PhiFour.pos_pair h0) (c := ∑ i, ∑ j, |J i j|) (by positivity) (PhiFour.pair_bound J)
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : V => ρ) (f := fun i (e : ℝ) => e ^ a i)
  rw [h]
  refine Finset.prod_nonneg fun i _ => ?_
  rcases Nat.even_or_odd (a i) with k | k
  · exact integral_nonneg fun e => k.pow_nonneg _
  · have m := hρ.even.integral_comp' (f := MeasurableEquiv.neg ℝ) (fun e : ℝ => e ^ a i)
    change ∫ e : ℝ, (-e) ^ a i ∂ρ = _ at m
    simp only [k.neg_pow, integral_neg] at m
    linarith

/-- What has to be proved for a Gibbs law. -/
lemma nw_gb_new (hρ : Law ρ) {J : Matrix V V ℝ} (h0 : ∀ x y, 0 ≤ J x y)
    (h : ∀ (n : ℕ) (x : V) (p : Fin n → V), ev ρ J (fun φ => φ x * ∏ i, φ (p i)) ≤ ∑ i, ev ρ J (fun φ => φ x * φ (p i)) * ev ρ J fun φ => ∏ j ∈ univ.erase i, φ (p j)) :
    nw_New (nw_gb ρ J) fun (x : V) φ => φ x where
  prob := nw_gb_prob hρ J
  int := nw_gb_all hρ J
  pos n p := by rw [nw_gb_ev hρ]; exact nw_ev_pos hρ h0 _ _
  le n x p := by simp only [nw_gb_ev hρ]; exact h n x p

end gibbs

section ising
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Newman's n-point inequality for Ising spins.** -/
theorem nw_ising (K : Sym2 V → ℝ≥0) (hK : ∀ x, K s(x, x) = 0) : nw_New (nw_gb (ising 1) fun x y => (K s(x, y) : ℝ)) fun (x : V) φ => φ x := by
  have h0 : ∀ x y : V, 0 ≤ (K s(x, y) : ℝ) := fun _ _ => NNReal.coe_nonneg _
  refine nw_gb_new (ising_law 1) h0 fun n x p => ?_
  have k := nw_cr K x univ p
  have c1 : cr K (dl x + nw_so univ p) = ENNReal.ofReal (ev (ising 1) (fun x y => (K s(x, y) : ℝ)) fun φ => φ x * ∏ i, φ (p i)) :=
    cr_ising K hK _ (by fun_prop) fun s => (nw_chi x univ p s).1.symm
  have c2 : ∀ i, cr K (dl x + dl (p i)) = ENNReal.ofReal (ev (ising 1) (fun x y => (K s(x, y) : ℝ)) fun φ => φ x * φ (p i)) := fun i =>
    cr_ising K hK _ (by fun_prop) fun s => by rw [Current.chi_add, Current.chi_dl, Current.chi_dl]
  have c3 : ∀ i, cr K (nw_so (univ.erase i) p) = ENNReal.ofReal (ev (ising 1) (fun x y => (K s(x, y) : ℝ)) fun φ => ∏ j ∈ univ.erase i, φ (p j)) := fun i =>
    cr_ising K hK _ (by fun_prop) fun s => (nw_chi x (univ.erase i) p s).2.symm
  have p2 : ∀ i, 0 ≤ ev (ising 1) (fun x y => (K s(x, y) : ℝ)) fun φ => φ x * φ (p i) := fun i => Spin.G_nonneg (ising_law 1) h0 _ _
  have p3 : ∀ i, 0 ≤ ev (ising 1) (fun x y => (K s(x, y) : ℝ)) fun φ => ∏ j ∈ univ.erase i, φ (p j) := fun i => nw_ev_pos (ising_law 1) h0 _ _
  rw [c1] at k
  simp only [c2, c3, ← ENNReal.ofReal_mul (p2 _)] at k
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (p2 i) (p3 i)] at k
  exact (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun i _ => mul_nonneg (p2 i) (p3 i))).1 k

end ising

section phi
variable {V : Type*} [Fintype V] [DecidableEq V] {l mu : ℝ}

/-- **Newman's n-point inequality for `φ⁴` spins**, with the single-site law `exp(-l φ⁴ - ½ mu φ²)`. The diagonal of `A` need not vanish. -/
theorem nw_phi (hl : 0 < l) {A : Matrix V V ℝ} (h0 : ∀ x y, 0 ≤ A x y) (sA : ∀ x y, A x y = A y x) : nw_New (nw_gb (nphi l mu) A) fun (x : V) φ => φ x := by
  have L := nphi_law (mu := mu) hl
  refine nw_gb_new L h0 fun n x p => ?_
  have c1 : ∀ I : Finset (Fin n), Continuous fun φ : V → ℝ => ∏ i ∈ I, φ (p i) := fun I => by fun_prop
  have lim : ∀ {f : (V → ℝ) → ℝ}, Continuous f → Tm nsq f → Tendsto (fun b => ev (bl l mu b) A f) atTop (𝓝 (ev (nphi l mu) A f)) := fun fc ft => ev_lim hl A fc ft
  refine le_of_tendsto_of_tendsto (lim (by fun_prop) ((Spin.tm_coord x).mul (nw_tm univ p)))
    (tendsto_finsetSum _ fun i _ => (lim (by fun_prop) ((Spin.tm_coord x).mul (Spin.tm_coord (p i)))).mul (lim (c1 _) (nw_tm (univ.erase i) p))) ?_
  filter_upwards [den_pos (mu * al l ^ 2)] with b hb
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = GS.th (mu * al l ^ 2) b := ⟨⟨_, one_div_nonneg.2 hb.2.le⟩, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, (Q : ℝ) = al l / be b ^ 3 := ⟨⟨_, div_nonneg (al_pos hl).le (pow_pos hb.1 _).le⟩, rfl⟩
  obtain ⟨An, hA⟩ : ∃ An : V → V → ℝ≥0, ∀ x y, (An x y : ℝ) = A x y := ⟨fun x y => ⟨A x y, h0 x y⟩, fun _ _ => rfl⟩
  have sC : ∀ x y, An x y = An y x := fun x y => NNReal.eq (by rw [hA, hA, sA])
  set K := KB θ Q An sC b with hK
  have E : ∀ {f : (V → ℝ) → ℝ}, Measurable f → ev (ising 1) (KM K) (fun φ => f fun x => Q * ∑ i, φ (x, i)) = ev (bl l mu b) A f := fun hf => by
    have := ev_block (θ := θ) (Q := Q) (J := An) (sJ := sC) (b := b) hf
    rw [hθ, hQ, show (fun x y => (An x y : ℝ)) = A from funext fun x => funext fun y => hA x y] at this
    simp only [hQ]
    exact this
  -- the blocks are linear functionals of the Ising spins
  have N0 : nw_New (nw_gb (ising 1) (KM K)) fun (q : V × Fin b) φ => φ q := nw_ising K KB_diag
  have N := N0.lin (s := fun x : V => (univ : Finset (Fin b)).map (Function.Embedding.sectR x (Fin b))) (w := fun _ _ => (Q : ℝ)) fun _ _ _ => Q.2
  have s : ∀ (y : V), nw_Y (fun (q : V × Fin b) (φ : V × Fin b → ℝ) => φ q) (fun x : V => (univ : Finset (Fin b)).map (Function.Embedding.sectR x (Fin b))) (fun _ _ => (Q : ℝ)) y
      = fun φ : V × Fin b → ℝ => (Q : ℝ) * ∑ i, φ (y, i) := fun y => by
    ext φ; unfold nw_Y; rw [sum_map, mul_sum]; rfl
  have k := N.le n x p
  simp only [s] at k
  simp only [nw_gb_ev (ising_law 1) (KM K)] at k
  have e1 := E (f := fun φ => φ x * ∏ i, φ (p i)) (by fun_prop)
  have e2 := fun i => E (f := fun φ => φ x * φ (p i)) (by fun_prop)
  have e3 := fun i => E (f := fun φ => ∏ j ∈ univ.erase i, φ (p j)) (by fun_prop)
  rw [← e1]
  simp only [← e2, ← e3]
  exact k

end phi
end Rg
