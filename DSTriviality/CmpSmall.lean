module

public import DSTriviality.CmpStep
public import DSTriviality.SmoothG

/-!
# The two-point function at small coupling against the smeared free covariance

`cmp0`: at bare mass² `-2` and small coupling, the two-point function of the model in a large region, summed against `S + α(1-α) z⁻² G`, is close to `G`, with an error that is small against the weight `pc q`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Dom DSTriviality.BF DSTriviality.Exit
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-- The source of `G` for the operator without the mass term. -/
noncomputable def hY (α ε : ℝ) (Y X : E4) : ℝ := Sc α ε X Y + α * (1 - α) * (X 3 ^ 2)⁻¹ * Gc α ε X Y

/-- A function on the half-space, as a source on the lattice with spacing `1/L`. -/
noncomputable def lsr (L : ℕ) (F : E4 → ℝ) (v : Z4) : ℝ := if 0 < v 3 then ((L : ℝ) ^ 2)⁻¹ * F (fun i => v i / L) else 0

lemma pc_om (q : ℝ) (y : E4) : pc q y = (y 3)⁻¹ * BF.om y ^ q := rfl

lemma pc_anti {q q' : ℝ} (h : q ≤ q') {y : E4} (hy : 0 < y 3) : pc q' y ≤ pc q y ∧ Fc q' y ≤ Fc q y := by
  have o := Real.rpow_le_rpow_of_exponent_ge (om_pos hy) om_le h
  exact ⟨mul_le_mul_of_nonneg_left o (by positivity), mul_le_mul_of_nonneg_left o (by positivity)⟩

lemma om_reg {ω : ℝ} (ω0 : 0 < ω) {y : E4} (hy : 0 < y 3) (h : ω < BF.om y) : ω / 2 ≤ y 3 ∧ ∀ i, |y i| ≤ 2 / ω := by
  have s : ∀ i, y i ^ 2 ≤ ∑ i, y i ^ 2 := fun i => Finset.single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have D : 0 < 1 + ∑ i, y i ^ 2 := by have := s 3; nlinarith [sq_nonneg (y 3)]
  have h' : ω * (1 + ∑ i, y i ^ 2) < 2 * y 3 := by unfold BF.om at h; rwa [lt_div_iff₀ D] at h
  have a : ω ≤ 2 * y 3 := by have := s 3; nlinarith [mul_nonneg ω0.le ((sq_nonneg (y 3)).trans (s 3))]
  have b : y 3 ≤ 2 / ω := by
    rw [le_div_iff₀ ω0]
    have := mul_le_mul_of_nonneg_left (s 3) ω0.le
    have : ω * y 3 ^ 2 ≤ 2 * y 3 := by linarith
    nlinarith
  refine ⟨by linarith, fun i => abs_le_of_sq_le_sq ?_ (by positivity)⟩
  have h1 := mul_le_mul_of_nonneg_left (s i) ω0.le
  have h2 : ω * y i ^ 2 ≤ 2 * (2 / ω) := by linarith
  have h3 : y i ^ 2 ≤ 2 * (2 / ω) / ω := by rw [le_div_iff₀ ω0]; linarith
  refine h3.trans (le_of_eq ?_); field_simp

lemma dq_low {ε R : ℝ} (e0 : 0 < ε) (R0 : 0 ≤ R) : ∃ c : ℝ, 0 < c ∧ ∀ X Y : E4, ‖Y‖ ≤ R → c * (1 + ∑ i, X i ^ 2) ≤ dq X Y + ε ^ 2 := by
  set A := 2 + (1 + 8 * R ^ 2) / ε ^ 2 with hA
  have A0 : 0 < A := by positivity
  refine ⟨A⁻¹, inv_pos.2 A0, fun X Y hY => ?_⟩
  rw [inv_mul_le_iff₀ A0]
  have y2 : ∑ i, Y i ^ 2 ≤ 4 * R ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => (show Y i ^ 2 ≤ R ^ 2 from ?_)).trans (le_of_eq (by simp))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm Y i).trans hY) 2
  have x2 : ∑ i, X i ^ 2 ≤ 2 * dq X Y + 2 * ∑ i, Y i ^ 2 := by
    unfold dq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (X i - 2 * Y i)]
  have d0 := dq_nn X Y
  have : A * (dq X Y + ε ^ 2) = 2 * dq X Y + 2 * ε ^ 2 + (1 + 8 * R ^ 2) / ε ^ 2 * dq X Y + (1 + 8 * R ^ 2) := by rw [hA]; field_simp; ring
  rw [this]
  have : 0 ≤ (1 + 8 * R ^ 2) / ε ^ 2 * dq X Y := by positivity
  nlinarith [sq_nonneg ε]

/-- The row bound for the sums `Ug`. -/
lemma row_Ug {l mu J q K : ℝ} {L : ℕ} (hL : 0 < L) (J0 : 0 < J) {V : Finset Z4} (hV : ∀ x ∈ V, 0 < x 3) (hl : 0 < l) (R : Row l mu J q K ((L : ℝ) ^ 6 / J) L V) {F : E4 → ℝ} {B : ℝ} (B0 : 0 ≤ B)
    (hF : ∀ y, 0 < y 3 → F y ≤ B * Fc q y) {x : Z4} (hx : x ∈ V) : Ug l mu J.toNNReal V (lsr L F) x ≤ B * K * pc q fun i => x i / L := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h := R ⟨x, hx⟩
  unfold Ug
  calc _ ≤ ∑ v ∈ V, ((L : ℝ) ^ 2)⁻¹ * B * (gg l mu J.toNNReal V x v * Fc q fun i => (v i : ℝ) / L) := Finset.sum_le_sum fun v hv => by
        unfold lsr; rw [ite_eq_left (hV v hv)]
        have := mul_le_mul_of_nonneg_left (hF (fun i => (v i : ℝ) / L) (div_pos (by exact_mod_cast hV v hv) l0)) (mul_nonneg (gg_nn (mu := mu) (J := J.toNNReal) hl V x v) (by positivity : 0 ≤ ((L : ℝ) ^ 2)⁻¹))
        linarith
    _ = ((L : ℝ) ^ 2)⁻¹ * B * (J * ∑ v : V, Fc q (fun i => (v : Z4) i / L) * Spin.G (nphi l mu) (res (fl J.toNNReal) V) v ⟨x, hx⟩) := by
        rw [← Finset.mul_sum, ← Finset.sum_coe_sort V, Finset.mul_sum (a := J)]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [gg_symm]; unfold gg
        rw [gV_in v.2 hx, Real.coe_toNNReal _ J0.le]; ring
    _ ≤ ((L : ℝ) ^ 2)⁻¹ * B * (J * (K * ((L : ℝ) ^ 6 / J) / (L : ℝ) ^ 4 * pc q fun i => (x i : ℝ) / L)) := by gcongr
    _ = _ := by field_simp

/-- **The comparison at `M² = -2`.** -/
theorem cmp0 {C α q q' : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) (a1 : 1 / 2 < α) (a2 : α ≤ 1) (q1 : 1 < q) (qq : q < q') (q2 : q' < 2) (qa : q' ≤ 1 + α)
    {ε δ R η : ℝ} (e0 : 0 < ε) (δ0 : 0 < δ) (R0 : 0 ≤ R) (η0 : 0 < η) : ∃ r κ0 L0 : ℝ, 0 < r ∧ 0 < κ0 ∧ ∀ {l mu : ℝ} {L H : ℕ} {V : Finset Z4}, 0 < l → l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + H)) ^ 2 ≤ κ0 → L0 ≤ L →
      (∀ x ∈ V, 0 < x 3 ∧ x 3 ≤ H) → (∀ x : Z4, (∀ i, |(x i : ℝ)| ≤ r * L) → (L : ℝ) ≤ r * x 3 → x ∈ V) →
      ∀ Y : E4, δ ≤ Y 3 → ‖Y‖ ≤ R → ∀ x ∈ V, |Ug l mu (Jc (nphi l mu)) V (lsr L (hY α ε Y)) x - Gc α ε (fun i => x i / L) Y| ≤ η * pc q fun i => x i / L := by
  have hα : -(1 / 2) < α := by linarith
  have C1 := (I one_pos 0).one
  have β0 : 0 ≤ α * (1 - α) := mul_nonneg (by linarith) (by linarith)
  have q'1 : 1 < q' := q1.trans qq
  -- the weights
  obtain ⟨c, c0, hc⟩ := dq_low e0 R0
  obtain ⟨Cg, Cg0, hG⟩ := Gc_pc hα (R := R) c0 δ0
  obtain ⟨Cs, Cs0, hS⟩ := Sc_Fc hα (R := R) c0 δ0
  have Y3 : ∀ {Y : E4}, ‖Y‖ ≤ R → Y 3 ≤ R := fun {Y} h => (le_abs_self _).trans ((norm_le_pi_norm Y 3).trans h)
  have G1 : ∀ X Y : E4, 0 < X 3 → δ ≤ Y 3 → ‖Y‖ ≤ R → 0 ≤ Gc α ε X Y ∧ Gc α ε X Y ≤ Cg * pc q' X := fun X Y hX h1 h2 =>
    ⟨Gc_nn hα e0 hX (δ0.trans_le h1), (hG ε X Y e0 hX h1 (Y3 h2) (hc X Y h2)).trans (mul_le_mul_of_nonneg_left (pc_anti qa hX).1 Cg0)⟩
  set Ch := Cs * ε ^ 2 + α * (1 - α) * Cg with hCh
  have Ch0 : 0 ≤ Ch := by positivity
  have H1 : ∀ X Y : E4, 0 < X 3 → δ ≤ Y 3 → ‖Y‖ ≤ R → 0 ≤ hY α ε Y X ∧ hY α ε Y X ≤ Ch * Fc q' X := fun X Y hX h1 h2 => by
    obtain ⟨g0, g1⟩ := G1 X Y hX h1 h2
    have s0 := Sc_nn hα e0 hX (δ0.trans_le h1)
    have s1 := (hS ε X Y e0 hX h1 (Y3 h2) (hc X Y h2)).trans (mul_le_mul_of_nonneg_left (pc_anti qa hX).2 (by positivity))
    refine ⟨add_nonneg s0 (mul_nonneg (by positivity) g0), ?_⟩
    have e : Fc q' X = (X 3 ^ 2)⁻¹ * pc q' X := Fc_eq q' X
    have := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ α * (1 - α) * (X 3 ^ 2)⁻¹)
    unfold hY
    rw [e] at s1 ⊢
    rw [hCh]; linarith
  set K := Kq C q' with hK
  have K0 : 0 < K := Kq_pos q'1 q2
  set A := Ch * K + Cg with hA
  have A0 : 0 ≤ A := by positivity
  -- the region
  obtain ⟨ω, ω0, ω1, hω⟩ : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ A * ω ^ (q' - q) ≤ η := by
    have t : Tendsto (fun ω : ℝ => A * ω ^ (q' - q)) (𝓝[>] 0) (𝓝 (A * 0)) := by
      refine Tendsto.const_mul _ ?_
      have := (Real.continuousAt_rpow_const 0 (q' - q) (Or.inr (by linarith : 0 ≤ q' - q))).tendsto
      rw [Real.zero_rpow (by linarith : q' - q ≠ 0)] at this
      exact this.mono_left nhdsWithin_le_nhds
    rw [mul_zero] at t
    obtain ⟨ω, ⟨h1, h2⟩, h3⟩ := (((t.eventually_le_const η0).and (Ioc_mem_nhdsGT one_pos : Ioc (0:ℝ) 1 ∈ 𝓝[>] 0)).and self_mem_nhdsWithin).exists
    exact ⟨ω, h2.1, h2.2, h1⟩
  set K1 : Set (E4 × E4) := (Metric.closedBall 0 (4 / ω) ∩ {X | ω / 4 ≤ X 3}) ×ˢ (Metric.closedBall 0 R ∩ {Y | δ ≤ Y 3}) with hK1
  have K1c : IsCompact K1 := ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))).prod ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop)))
  have K1U : K1 ⊆ HU := fun z hz => ⟨lt_of_lt_of_le (by positivity) hz.1.2, δ0.trans_le hz.2.2⟩
  obtain ⟨M, M0, hM⟩ := taylor3 HU_open (Gc_smooth hα e0) K1c K1U
  have hc' : ContinuousOn (fun z : E4 × E4 => hY α ε z.2 z.1) HU := by
    have c1 : ContinuousOn (fun z : E4 × E4 => α * (1 - α) * (z.1 3 ^ 2)⁻¹) HU := continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop : Continuous fun z : E4 × E4 => z.1 3 ^ 2).continuousOn fun z hz => (pow_pos hz.1 2).ne')
    exact (Sc_cont hα e0).add (c1.mul (Gc_cont hα e0))
  obtain ⟨h1, hh1⟩ := K1c.exists_bound_of_continuousOn (hc'.mono K1U)
  set g := (q - 1) * (2 - q) with hg
  have g0 : 0 < g := mul_pos (by linarith) (by linarith)
  set P0 := ω / 2 * ω ^ q with hP0
  have P00 : 0 < P0 := by positivity
  set D1 := η * P0 * g * ω ^ 2 / 512 with hD1
  have D10 : 0 < D1 := by positivity
  obtain ⟨ρ1, ρ10, hρ1⟩ := Metric.uniformContinuousOn_iff.1 (K1c.uniformContinuousOn_of_continuous (hc'.mono K1U)) (D1 / 8) (by positivity)
  -- the radius
  obtain ⟨ρ, ρ0, r1, r2, r3, r4, r5⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ω / 4 ∧ ρ ≤ 1 / 32 ∧ 32000 * ρ ≤ g / 16 ∧ ρ < ρ1 ∧ 2 * M * ρ ≤ D1 / 4 := by
    refine ⟨min (min (ω / 4) (1 / 32)) (min (g / 16 / 32000) (min (ρ1 / 2) (D1 / (4 * (2 * M + 1))))), by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have := (min_le_right (min (ω / 4) (1 / 32)) (min (g / 16 / 32000) (min (ρ1 / 2) (D1 / (4 * (2 * M + 1)))))).trans (min_le_left _ _)
      linarith
    · have := ((min_le_right (min (ω / 4) (1 / 32)) (min (g / 16 / 32000) (min (ρ1 / 2) (D1 / (4 * (2 * M + 1)))))).trans (min_le_right _ _)).trans (min_le_left _ _)
      linarith
    · have := ((min_le_right (min (ω / 4) (1 / 32)) (min (g / 16 / 32000) (min (ρ1 / 2) (D1 / (4 * (2 * M + 1)))))).trans (min_le_right _ _)).trans (min_le_right _ _)
      have k := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * M + 1)
      have e : (2 * M + 1) * (D1 / (4 * (2 * M + 1))) = D1 / 4 := by field_simp
      rw [e] at k
      refine le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) k
  set W := A * (4 / ω) with hW
  have W0 : 0 ≤ W := by positivity
  set Z := 2 ^ 42 * C ^ 4 * (ρ ^ 2 * |h1| + W + W) + 1 with hZ
  have Z0 : 0 < Z := by positivity
  set κ0 := min (min (1 / (2 ^ 50 * C ^ 4)) (cq C q')) (min (D1 * ρ ^ 2 / 4 / Z) (g * ρ ^ 2 * ω ^ 2 / 512 / (2 ^ 25 * C ^ 4))) with hκ0
  refine ⟨4 / ω, κ0, max K (2 / ρ), by positivity, ?_, ?_⟩
  · exact lt_min (lt_min (by positivity) (cq_pos q'1 q2 C1)) (lt_min (by positivity) (by positivity))
  intro l mu L H V hl hκ hL hV reg Y Y1 Y2
  have k1 : κ0 ≤ 1 / (2 ^ 50 * C ^ 4) := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ0 ≤ cq C q' := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ0 * Z ≤ D1 * ρ ^ 2 / 4 := by rw [← le_div_iff₀ Z0]; exact (min_le_right _ _).trans (min_le_left _ _)
  have k4 : 2 ^ 25 * C ^ 4 * κ0 ≤ g * ρ ^ 2 * ω ^ 2 / 512 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  have small : 2 ^ 50 * C ^ 4 * κ0 ≤ 1 := by rw [le_div_iff₀ (by positivity)] at k1; linarith
  have κ00 : 0 ≤ κ0 := le_trans (by positivity) hκ
  set J := Jc (nphi l mu) with hJ
  have J0 : 0 < J := Jc_pos (nphi_law hl) (GS.lieb_phi hl mu) (fin_phi hl mu) (Flat.bdd_phi hl mu)
  have Jp : (0 : ℝ) < J := by exact_mod_cast J0
  have l0 : (0 : ℝ) < L := K0.trans_le ((le_max_left _ _).trans hL)
  have L0 : 0 < L := by exact_mod_cast l0
  have ρL : 2 ≤ ρ * L := by have := (le_max_right _ _).trans hL; rw [div_le_iff₀ ρ0] at this; linarith
  have X3 : ∀ x : Z4, 0 < x 3 → (0 : ℝ) < x 3 / L := fun x h => div_pos (by exact_mod_cast h) l0
  set U : Z4 → ℝ := Ug l mu J V (lsr L (hY α ε Y)) with hU
  set w : Z4 → ℝ := fun x => Gc α ε (fun i => x i / L) Y with hw
  have ls0 : ∀ v, 0 ≤ lsr L (hY α ε Y) v := fun v => by
    unfold lsr; split_ifs with h
    · exact mul_nonneg (by positivity) (H1 _ Y (X3 v h) Y1 Y2).1
    · exact le_rfl
  have U0 : ∀ x, 0 ≤ U x := fun x => Ug_nn hl ls0 x
  have Ub : ∀ x ∈ V, U x ≤ Ch * K * pc q' fun i => x i / L := fun x hx => by
    have R := row_small hl I q'1 q2 (H := H) (hκ.trans k2) ((le_max_left _ _).trans hL) hV
    have := row_Ug L0 Jp (fun x hx => (hV x hx).1) hl R Ch0 (fun y hy => (H1 y Y hy Y1 Y2).2) hx
    rwa [Real.toNNReal_coe] at this
  have pn : ∀ (r : ℝ) (x : Z4), 0 < x 3 → 0 < pc r fun i => (x i : ℝ) / L := fun r x h => pc_pos (X3 x h)
  have both : ∀ x ∈ V, |U x - w x| ≤ A * pc q' fun i => x i / L := fun x hx => by
    obtain ⟨w0, w1⟩ := G1 (fun i => (x i : ℝ) / L) Y (X3 x (hV x hx).1) Y1 Y2
    have a := Ub x hx
    have b := U0 x
    have p := (pn q' x (hV x hx).1).le
    have e1 : 0 ≤ Ch * K * pc q' fun i => (x i : ℝ) / L := by positivity
    have e2 : 0 ≤ Cg * pc q' fun i => (x i : ℝ) / L := by positivity
    rw [abs_le, hA]
    simp only [hw]
    constructor <;> linarith
  -- outside the region
  have out : ∀ x ∈ V, BF.om (fun i => (x i : ℝ) / L) ≤ ω → |U x - w x| ≤ η * pc q fun i => x i / L := fun x hx h => by
    refine (both x hx).trans ?_
    have x0 := X3 x (hV x hx).1
    have o := om_pos (y := fun i => (x i : ℝ) / L) x0
    have e : pc q' (fun i => (x i : ℝ) / L) = BF.om (fun i => (x i : ℝ) / L) ^ (q' - q) * pc q fun i => (x i : ℝ) / L := by
      rw [pc_om, pc_om, mul_left_comm, ← Real.rpow_add o]; congr 2; ring
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hω) (pn q x (hV x hx).1).le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow o.le h (by linarith)) A0
  -- the radius of the cubes
  set r := ⌊ρ * L⌋₊ with hr
  have rl : (r : ℝ) ≤ ρ * L := Nat.floor_le (by positivity)
  have ru : ρ * L / 2 ≤ r := by have := Nat.lt_floor_add_one (ρ * L); rw [← hr] at this; linarith
  have r0 : 0 < r := by have : (0 : ℝ) < r := by linarith
                        exact_mod_cast this
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  have rL : (r : ℝ) / L ≤ ρ := by rw [div_le_iff₀ l0]; exact rl
  set V' := V.filter fun x => ω < BF.om fun i => (x i : ℝ) / L with hV'
  -- the cube of a point in the region
  have cube : ∀ x ∈ V', ∀ z : Z4, nrm z ≤ r → z + x ∈ V ∧ (((fun i => ((z + x) i : ℝ) / L), Y) : E4 × E4) ∈ K1 ∧ ω / 4 ≤ ((z + x) 3 : ℝ) / L := fun x hx z hz => by
    obtain ⟨xV, xo⟩ := Finset.mem_filter.1 hx
    obtain ⟨b1, b2⟩ := om_reg ω0 (X3 x (hV x xV).1) xo
    have zi : ∀ i, |(z i : ℝ) / L| ≤ ω / 4 := fun i => by
      have h : ((z i).natAbs : ℝ) ≤ r := by exact_mod_cast (le_nrm z i).trans hz
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rw [abs_div, abs_of_pos l0]
      exact ((div_le_div_of_nonneg_right h l0.le).trans rL).trans r1
    have sp : ∀ i, ((z + x) i : ℝ) / L = (z i : ℝ) / L + x i / L := fun i => by rw [Pi.add_apply]; push_cast; ring
    have c3 : ω / 4 ≤ ((z + x) 3 : ℝ) / L := by rw [sp]; have := (abs_le.1 (zi 3)).1; linarith
    have ci : ∀ i, |((z + x) i : ℝ) / L| ≤ 4 / ω := fun i => by
      rw [sp]
      have : ω / 4 ≤ 2 / ω := by rw [div_le_div_iff₀ (by norm_num) ω0]; nlinarith
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ 2 / ω + 2 / ω := add_le_add ((zi i).trans this) (b2 i)
        _ = _ := by ring
    refine ⟨reg _ (fun i => ?_) ?_, ⟨⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ci i), c3⟩, ⟨mem_closedBall_zero_iff.2 Y2, Y1⟩⟩, c3⟩
    · have := ci i; rwa [abs_div, abs_of_pos l0, div_le_iff₀ l0] at this
    · rw [le_div_iff₀ l0] at c3
      rw [div_mul_eq_mul_div, le_div_iff₀ ω0]; linarith
  -- one step
  set er := D1 * ρ ^ 2 * (3 / 4) with her
  have step : ∀ x ∈ V', |U x - w x - ∑ z ∈ zb r, E l mu J r z * (U (z + x) - w (z + x))| ≤ er := fun x hx => by
    obtain ⟨xV, xo⟩ := Finset.mem_filter.1 hx
    have cz := cube x hx
    have hx3 := (hV x xV).1
    have x0 := cz 0 (by rw [nrm_zero]; exact Nat.zero_le _)
    rw [zero_add] at x0
    have sub : cu x r ⊆ V := fun v hv => by
      have := (cz (v - x) (mem_cu.1 hv).le).1
      rwa [sub_add_cancel] at this
    have rH : r ≤ H := by
      obtain ⟨b1, -⟩ := om_reg ω0 (X3 x hx3) xo
      have b1' : ω / 2 * L ≤ x 3 := by rwa [le_div_iff₀ l0] at b1
      have : (r : ℝ) ≤ H := by
        have h2 : (x 3 : ℝ) ≤ H := by exact_mod_cast (hV x xV).2
        have := mul_le_mul_of_nonneg_right r1 l0.le
        have : ω / 4 * (L : ℝ) ≤ ω / 2 * L := mul_le_mul_of_nonneg_right (by linarith) l0.le
        linarith
      exact_mod_cast this
    set X : E4 := fun i => (x i : ℝ) / L with hX
    have Xp : 0 < X 3 := X3 x hx3
    -- the values in the cube
    have val : ∀ y ∈ V, nrm (y - x) ≤ r → Ch * K * (pc q' fun i => (y i : ℝ) / L) ≤ W ∧ Cg * (pc q' fun i => (y i : ℝ) / L) ≤ W := fun y hy hn => by
      have h3 := (cz (y - x) hn).2.2
      rw [sub_add_cancel] at h3
      have y0 := X3 y (hV y hy).1
      have p : (pc q' fun i => (y i : ℝ) / L) ≤ 4 / ω := by
        rw [pc_om]
        have o1 : BF.om (fun i => (y i : ℝ) / L) ^ q' ≤ 1 := Real.rpow_le_one (om_pos (y := fun i => (y i : ℝ) / L) y0).le om_le (by linarith)
        have o2 : ((y 3 : ℝ) / L)⁻¹ ≤ 4 / ω := by rw [show 4 / ω = (ω / 4)⁻¹ from (inv_div _ _).symm]; exact inv_anti₀ (by positivity) h3
        exact (mul_le_of_le_one_right (by positivity) o1).trans o2
      constructor
      · exact mul_le_mul (by rw [hA]; linarith) p (pn q' y (hV y hy).1).le A0
      · exact mul_le_mul (by rw [hA]; linarith [mul_nonneg Ch0 K0.le]) p (pn q' y (hV y hy).1).le A0
    set F : E4 × E4 → ℝ := fun z => Gc α ε z.1 z.2 with hF
    set ZZ : E4 × E4 := (X, Y) with hZZ
    have sum1 : ∀ z : Z4, (((fun i => (z i : ℝ) / L), 0) : E4 × E4) = ∑ i, ((z i : ℝ) / L) • ei i := fun z => by
      have : (fun i => (z i : ℝ) / L) = ∑ i, ((z i : ℝ) / L) • (Pi.single i 1 : E4) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      unfold ei
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; exact this
      · rw [Prod.snd_sum]; simp
    have pde := Gc_pde hα e0 Xp (δ0.trans_le Y1)
    have os := one_step (H := H) hl (I hl mu) hJ hκ small r0 rH sub (h := lsr L (hY α ε Y)) (w := w) ls0 (h0 := ((L : ℝ) ^ 2)⁻¹ * hY α ε Y X) (h1 := ((L : ℝ) ^ 2)⁻¹ * |h1|) (ω := ((L : ℝ) ^ 2)⁻¹ * (D1 / 8)) (τ := M * ρ ^ 3) (M := W) (W := W)
      (fun v hv => ?_) ?_ W0 (fun y hy hn => (Ub y hy).trans (val y hy hn).1) ?_ (c := fun i => fderiv ℝ F ZZ (ei i) / L) (B := fun i j => hess F ZZ (ei i) (ei j) / (L : ℝ) ^ 2) ?_ fun z hz => ?_
    · refine os.trans ?_
      have rr : ((r : ℝ) / L) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) rL 2
      have t1 : 2 * (r : ℝ) ^ 2 * (((L : ℝ) ^ 2)⁻¹ * (D1 / 8)) ≤ D1 * ρ ^ 2 / 4 := by
        calc _ = ((r : ℝ) / L) ^ 2 * (D1 / 4) := by field_simp; ring
          _ ≤ ρ ^ 2 * (D1 / 4) := by gcongr
          _ = _ := by ring
      have t2 : 2 * (M * ρ ^ 3) ≤ D1 * ρ ^ 2 / 4 := by
        calc _ = 2 * M * ρ * ρ ^ 2 := by ring
          _ ≤ D1 / 4 * ρ ^ 2 := by gcongr
          _ = _ := by ring
      have t3 : 2 ^ 42 * C ^ 4 * κ0 * ((r : ℝ) ^ 2 * (((L : ℝ) ^ 2)⁻¹ * |h1|) + W + W) ≤ D1 * ρ ^ 2 / 4 := by
        have : (r : ℝ) ^ 2 * (((L : ℝ) ^ 2)⁻¹ * |h1|) ≤ ρ ^ 2 * |h1| := by
          calc _ = ((r : ℝ) / L) ^ 2 * |h1| := by field_simp
            _ ≤ _ := by gcongr
        calc _ ≤ 2 ^ 42 * C ^ 4 * κ0 * (ρ ^ 2 * |h1| + W + W) := by gcongr
          _ ≤ κ0 * Z := by rw [hZ]; linarith
          _ ≤ _ := k3
      rw [her]; linarith
    · -- the source in the cube
      have m := cz (v - x) (mem_cu.1 hv).le
      rw [sub_add_cancel] at m
      have v3 : 0 < v 3 := (hV v m.1).1
      unfold lsr
      rw [ite_eq_left v3, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have d : dist (((fun i => (v i : ℝ) / L), Y) : E4 × E4) (X, Y) < ρ1 := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        refine lt_of_le_of_lt ((dist_pi_le_iff ρ0.le).2 fun i => ?_) r4
        have h : (((v - x) i).natAbs : ℝ) ≤ r := by exact_mod_cast (le_nrm (v - x) i).trans (mem_cu.1 hv).le
        rw [Nat.cast_natAbs, Int.cast_abs] at h
        rw [Real.dist_eq, hX, ← sub_div, abs_div, abs_of_pos l0]
        refine (div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) h) l0.le).trans rL
        rw [Pi.sub_apply]; push_cast; rfl
      have := hρ1 _ m.2.1 _ x0.2.1 d
      rw [Real.dist_eq] at this
      exact this.le
    · rw [abs_mul, abs_of_pos (by positivity : 0 < ((L : ℝ) ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_left ((hh1 _ x0.2.1).trans (le_abs_self h1)) (by positivity)
    · obtain ⟨w0, w1⟩ := G1 X Y Xp Y1 Y2
      change |Gc α ε X Y| ≤ W
      rw [abs_of_nonneg w0]
      exact w1.trans (val x xV (by rw [sub_self, nrm_zero]; exact Nat.zero_le _)).2
    · rw [← Finset.sum_div, pde]; unfold hY; field_simp; ring
    · have zr := mem_zb.1 hz
      have T := hM ZZ ((fun i => (z i : ℝ) / L), 0) fun s hs => ?_
      · have e1 : ZZ + ((fun i => (z i : ℝ) / L), 0) = ((fun i => ((z + x) i : ℝ) / L), Y) := by
          rw [hZZ]; refine Prod.ext ?_ (by simp)
          ext i; simp only [Prod.fst_add, Pi.add_apply, hX]; push_cast; ring
        have nz : ‖(((fun i => (z i : ℝ) / L), 0) : E4 × E4)‖ ≤ ρ := by
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
          refine (pi_norm_le_iff_of_nonneg ρ0.le).2 fun i => ?_
          have h : ((z i).natAbs : ℝ) ≤ r := by exact_mod_cast (le_nrm z i).trans zr
          rw [Nat.cast_natAbs, Int.cast_abs] at h
          rw [Real.norm_eq_abs, abs_div, abs_of_pos l0]
          exact (div_le_div_of_nonneg_right h l0.le).trans rL
        have e2 : fderiv ℝ F ZZ ((fun i => (z i : ℝ) / L), 0) = ∑ i, fderiv ℝ F ZZ (ei i) / L * (z i : ℝ) := by
          rw [sum1, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
        have e3 : hess F ZZ ((fun i => (z i : ℝ) / L), 0) ((fun i => (z i : ℝ) / L), 0) = ∑ i, ∑ j, hess F ZZ (ei i) (ei j) / (L : ℝ) ^ 2 * ((z i : ℝ) * z j) := by
          rw [sum1, map_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, _root_.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]; field_simp
        rw [e1, e2, e3] at T
        refine le_trans (le_of_eq ?_) (T.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nz 3) M0))
        congr 1; simp only [hw, hF, hZZ, hX]; ring
      · -- the segment
        obtain ⟨b1, b2⟩ := om_reg ω0 (X3 x hx3) xo
        have zi : ∀ i, |(z i : ℝ) / L| ≤ ω / 4 := fun i => by
          have h : ((z i).natAbs : ℝ) ≤ r := by exact_mod_cast (le_nrm z i).trans zr
          rw [Nat.cast_natAbs, Int.cast_abs] at h
          rw [abs_div, abs_of_pos l0]
          exact ((div_le_div_of_nonneg_right h l0.le).trans rL).trans r1
        have szi : ∀ i, |s * ((z i : ℝ) / L)| ≤ ω / 4 := fun i => by
          rw [abs_mul, abs_of_nonneg hs.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (zi i)
        have e : ZZ + s • (((fun i => (z i : ℝ) / L), 0) : E4 × E4) = ((fun i => X i + s * ((z i : ℝ) / L)), Y) := by
          rw [hZZ]; refine Prod.ext ?_ (by simp)
          ext i; simp
        rw [e]
        refine ⟨⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_), ?_⟩, ⟨mem_closedBall_zero_iff.2 Y2, Y1⟩⟩
        · have : ω / 4 ≤ 2 / ω := by rw [div_le_div_iff₀ (by norm_num) ω0]; nlinarith
          rw [Real.norm_eq_abs]
          calc _ ≤ _ := abs_add_le _ _
            _ ≤ 2 / ω + 2 / ω := add_le_add (b2 i) ((szi i).trans this)
            _ = _ := by ring
        · change ω / 4 ≤ X 3 + s * ((z 3 : ℝ) / L)
          have := (abs_le.1 (szi 3)).1
          change ω / 2 ≤ X 3 at b1
          linarith
  -- the supersolution
  have sup : ∀ x ∈ V', er + ∑ z ∈ zb r, E l mu J r z * (η * pc q fun i => ((z + x) i : ℝ) / L) < η * pc q fun i => (x i : ℝ) / L := fun x hx => by
    obtain ⟨xV, xo⟩ := Finset.mem_filter.1 hx
    have hx3 := (hV x xV).1
    obtain ⟨b1, b2⟩ := om_reg ω0 (X3 x hx3) xo
    have x0 : (0 : ℝ) < x 3 := by exact_mod_cast hx3
    have b1' : ω / 2 * L ≤ x 3 := by rwa [le_div_iff₀ l0] at b1
    have b2' : (x 3 : ℝ) ≤ 2 / ω * L := by have := (le_abs_self _).trans (b2 3); rwa [div_le_iff₀ l0] at this
    have rx : (r : ℝ) ≤ x 3 := by
      have := mul_le_mul_of_nonneg_right r1 l0.le
      have : ω / 4 * (L : ℝ) ≤ ω / 2 * L := mul_le_mul_of_nonneg_right (by linarith) l0.le
      linarith
    have mn : min ((r : ℝ) / L) (r / x 3) ≤ ρ := (min_le_left _ _).trans rL
    have st := pc_step (l := l) (mu := mu) (J := J) hl q1 (by linarith) L0 (x := x) (by omega) r0 (by exact_mod_cast rx) (mn.trans r2)
    set u := (r : ℝ) / x 3 with hu
    have u0 : 0 < u := by positivity
    have ul : ρ * ω / 4 ≤ u := by
      rw [hu, le_div_iff₀ x0]
      calc _ ≤ ρ * ω / 4 * (2 / ω * L) := by gcongr
        _ = ρ * L / 2 := by field_simp; ring
        _ ≤ _ := ru
    have rH : r ≤ H := by
      have h2 : (x 3 : ℝ) ≤ H := by exact_mod_cast (hV x xV).2
      exact_mod_cast rx.trans h2
    obtain ⟨p1, p2, p3, -, -⟩ := fac hl (I hl mu) hJ hκ small r r0 rH
    have m1 : u ^ 2 ≤ mo l mu J r / (x 3 : ℝ) ^ 2 := by
      rw [hu, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (le_mul_of_one_le_right (sq_nonneg _) p1).trans (mo_ge hl r)
    have pcx := pn q x hx3
    have br : (1 + 16000 * min ((r : ℝ) / L) (r / x 3) * u ^ 2) * ph l mu J r - (q - 1) * (2 - q) / 8 * (mo l mu J r / (x 3 : ℝ) ^ 2) ≤ 1 - g * ρ ^ 2 * ω ^ 2 / 512 := by
      have a : 16000 * min ((r : ℝ) / L) (r / x 3) * u ^ 2 * ph l mu J r ≤ g / 16 * u ^ 2 := by
        have mn0 : 0 ≤ min ((r : ℝ) / L) (r / x 3) := by positivity
        calc _ ≤ 16000 * ρ * u ^ 2 * 2 := by gcongr; linarith
          _ = 32000 * ρ * u ^ 2 := by ring
          _ ≤ _ := by gcongr
      have b := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ g / 8)
      have c : g * ρ ^ 2 * ω ^ 2 / 256 ≤ g / 16 * u ^ 2 := by
        calc _ = g / 16 * (ρ * ω / 4) ^ 2 := by ring
          _ ≤ _ := by gcongr
      rw [← hg]
      linarith
    have lowp : P0 ≤ pc q fun i => (x i : ℝ) / L := by
      rw [pc_om, hP0]
      refine mul_le_mul ?_ (Real.rpow_le_rpow ω0.le xo.le (by linarith)) (by positivity) (by positivity)
      have : (x 3 : ℝ) / L ≤ 2 / ω := (le_abs_self _).trans (b2 3)
      rw [show ω / 2 = (2 / ω)⁻¹ from (inv_div _ _).symm]; exact inv_anti₀ (div_pos x0 l0) this
    have e : ∑ z ∈ zb r, E l mu J r z * (η * pc q fun i => ((z + x) i : ℝ) / L) = η * ∑ z ∈ zb r, E l mu J r z * pc q fun i => ((z + x) i : ℝ) / L := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _
    rw [e]
    have s1 := mul_le_mul_of_nonneg_left (st.trans (mul_le_mul_of_nonneg_left br pcx.le)) η0.le
    have s2 : D1 * ρ ^ 2 ≤ η * ((pc q fun i => (x i : ℝ) / L) * (g * ρ ^ 2 * ω ^ 2 / 512)) := by
      calc _ = η * (P0 * (g * ρ ^ 2 * ω ^ 2 / 512)) := by rw [hD1]; ring
        _ ≤ _ := by gcongr
    have s3 : 0 < D1 * ρ ^ 2 := by positivity
    rw [her]
    linarith
  -- the maximum principle
  have er0 : 0 ≤ er := by positivity
  have key : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → ∀ x ∈ V', σ * (U x - w x) ≤ η * pc q fun i => (x i : ℝ) / L := fun σ hσ => by
    refine maxp (l := l) (mu := mu) (J := J) hl (V := V') (u := fun x => σ * (U x - w x)) (w := fun x => η * pc q fun i => (x i : ℝ) / L) (a := fun _ => er) (R := fun _ => r)
      (fun x hx => mul_pos η0 (pn q x (hV x (Finset.mem_filter.1 hx).1).1)) (fun _ _ => er0) (fun x hx z hz hn => ?_) (fun x hx => ?_) sup
    · have zV := (cube x hx z hz.le).1
      have o : BF.om (fun i => ((z + x) i : ℝ) / L) ≤ ω := not_lt.1 fun k => hn (Finset.mem_filter.2 ⟨zV, k⟩)
      refine ⟨(mul_pos η0 (pn q _ (hV _ zV).1)).le, le_trans ?_ (out _ zV o)⟩
      rcases hσ with e | e <;> rw [e]
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    · have s := abs_le.1 (step x hx)
      have e : ∑ z ∈ zb r, E l mu J r z * (σ * (U (z + x) - w (z + x))) = σ * ∑ z ∈ zb r, E l mu J r z * (U (z + x) - w (z + x)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _
      rw [e]
      rcases hσ with e | e <;> rw [e] <;> linarith [s.1, s.2]
  intro x hx
  by_cases h : ω < BF.om fun i => (x i : ℝ) / L
  · have m : x ∈ V' := Finset.mem_filter.2 ⟨hx, h⟩
    rw [abs_le]
    constructor
    · have := key (-1) (Or.inr rfl) x m; linarith
    · have := key 1 (Or.inl rfl) x m; linarith
  · exact out x hx (not_lt.1 h)

end FlatTriviality
