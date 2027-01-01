import RealTime.ScaleLog
import DSTriviality.ModeLog

/-!
# The eigenvalue of the lowest mode, with one logarithm

`ModeLog.lean` shows that the lowest mode of the critical model on the sphere tends to one if `(l/J²) log(1/a) → 0`, and bounds its eigenvalue.  With `zeta_one` the eigenvalue tends to `1/2`, the value of the free field.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)
open FlatTriviality

namespace RealTime.Scale

/-- The eigenvalue of a lowest mode of a region. -/
lemma low_eigen {l b J a B κ e ζ U E : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (U0 : 0 ≤ U) (E0 : 0 ≤ E) {V : Finset Site} {ρ : V → ℝ} (H : OkZ B κ (I4 / 2) (I4 + 1) l (2 * b) J.toNNReal a V e ζ ρ)
    {u : Site → ℝ} {τ : ℝ} (L : IsLow l b J a V u τ) (t0 : 0 ≤ τ) (t1 : τ ≤ ζ * (1 + U ^ 2)) (uU : ∀ x ∈ V, u x ≤ U) (u1 : ∑ x ∈ V, vS a x * |u x - 1| ≤ E * e) :
    |τ - ζ / 2| ≤ ζ * ((2 * U * (I4 + 1) / I4 + 4 * E / I4 * (1 + U ^ 2)) * e) := by
  have I0 := I4_pos
  have z0 := H.z0
  have Je : 0 < J.toNNReal := Real.toNNReal_pos.2 J0
  have m0 : ∀ x, 0 < vS a x := fun x => by rw [vS_ms]; exact ms_pos a0 x
  have sy : ∀ x y : Site, lowK l b J a V x y = lowK l b J a V y x := fun x y => by unfold lowK; simp only [mul_comm]
  have row : ∀ x : V, |2 * ∑ z ∈ V, vS a z * lowK l b J a V x.1 z - ζ| ≤ ζ * ρ x := fun x => by
    have h := mul_le_mul_of_nonneg_left (H.row x) z0.le
    have e1 : ∑ z : V, ms a z.1 * Gz ζ l (2 * b) J.toNNReal a V x z = (∑ z ∈ V, vS a z * lowK l b J a V x.1 z) / ζ := by
      rw [Finset.sum_div, ← Finset.sum_coe_sort V fun z => vS a z * lowK l b J a V x.1 z / ζ]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold Gz
      rw [← S2S hl Je a0, ← low_Gs (b := b) hl J0 a0 V x z, vS_ms]; ring
    rw [e1, ← abs_of_pos z0, ← abs_mul, abs_of_pos z0] at h
    refine le_trans (le_of_eq ?_) h
    congr 1; field_simp
  set v := ∑ x ∈ V, vS a x with hv
  have v1 : v = ∑ x : V, ms a x.1 := by rw [hv, ← Finset.sum_coe_sort V (vS a)]; exact Finset.sum_congr rfl fun x _ => by rw [vS_ms]
  set X := ∑ x ∈ V, vS a x * u x with hX
  have Xv : |X - v| ≤ E * e := by
    refine le_trans ?_ u1
    rw [hX, hv, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => le_of_eq ?_)
    rw [← mul_sub_one, abs_mul, abs_of_pos (m0 x)]
  have key : (2 * τ - ζ) * X = ∑ x : V, vS a x.1 * (u x.1 * (2 * ∑ z ∈ V, vS a z * lowK l b J a V x.1 z - ζ)) := by
    rw [Finset.sum_coe_sort V fun x => vS a x * (u x * (2 * ∑ z ∈ V, vS a z * lowK l b J a V x z - ζ))]
    have e1 : τ * X = ∑ x ∈ V, vS a x * (u x * ∑ z ∈ V, vS a z * lowK l b J a V x z) := by
      calc τ * X = ∑ x ∈ V, vS a x * ∑ z ∈ V, vS a z * (lowK l b J a V x z * u z) := by
            rw [hX, Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx => by rw [L.eigen x hx]; ring
        _ = ∑ x ∈ V, ∑ z ∈ V, vS a x * (vS a z * (lowK l b J a V x z * u z)) := Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
        _ = ∑ z ∈ V, ∑ x ∈ V, vS a x * (vS a z * (lowK l b J a V x z * u z)) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun z _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by rw [sy x z]; ring
    calc (2 * τ - ζ) * X = 2 * (τ * X) - ζ * X := by ring
      _ = _ := by
        rw [e1, hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
  have up : |2 * τ - ζ| * |X| ≤ ζ * U * (e * v) := by
    rw [← abs_mul, key]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∑ x : V, ζ * U * (ms a x.1 * ρ x) ≤ ζ * U * (e * v) := by
      rw [← Finset.mul_sum, v1]; exact mul_le_mul_of_nonneg_left H.small (by positivity)
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) h
    have u0 := L.nonneg x.1 x.2
    rw [abs_mul, abs_mul, abs_of_pos (m0 x.1), abs_of_nonneg u0, vS_ms]
    calc _ ≤ ms a x.1 * (U * (ζ * ρ x)) := mul_le_mul_of_nonneg_left (mul_le_mul (uU x.1 x.2) (row x) (abs_nonneg _) U0) (ms_pos a0 x.1).le
      _ = _ := by ring
  have lo := H.vol1; have hi := H.vol2
  rw [← v1] at lo hi
  have e0 := H.e0
  have t3 : |2 * τ - ζ| ≤ 2 * ζ * (1 + U ^ 2) := by
    have : 0 ≤ ζ * U ^ 2 := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- `|2τ - ζ| I₄/2 ≤ |2τ - ζ| (|X| + E e)`
  have X1 : I4 / 2 ≤ |X| + E * e := by linarith [le_abs_self X, (abs_le.1 Xv).1]
  have f1 : |2 * τ - ζ| * (I4 / 2) ≤ ζ * U * (e * (I4 + 1)) + 2 * ζ * (1 + U ^ 2) * (E * e) := by
    calc _ ≤ |2 * τ - ζ| * (|X| + E * e) := mul_le_mul_of_nonneg_left X1 (abs_nonneg _)
      _ = |2 * τ - ζ| * |X| + |2 * τ - ζ| * (E * e) := by ring
      _ ≤ ζ * U * (e * v) + 2 * ζ * (1 + U ^ 2) * (E * e) := add_le_add up (mul_le_mul_of_nonneg_right t3 (by positivity))
      _ ≤ _ := by gcongr
  have f2 : |τ - ζ / 2| = |2 * τ - ζ| / 2 := by
    rw [show τ - ζ / 2 = (2 * τ - ζ) / 2 by ring, abs_div, abs_of_pos (two_pos : (0:ℝ) < 2)]
  have f3 : 0 ≤ ζ * U * (e * (I4 + 1)) := by positivity
  have f5 : 0 ≤ 2 * ζ * (1 + U ^ 2) * (E * e) := by positivity
  have f4 : ζ * ((2 * U * (I4 + 1) / I4 + 4 * E / I4 * (1 + U ^ 2)) * e) * I4 = 2 * (ζ * U * (e * (I4 + 1))) + 2 * (2 * ζ * (1 + U ^ 2) * (E * e)) := by field_simp; ring
  rw [f2]
  refine le_of_mul_le_mul_right ?_ I0
  rw [f4]
  linarith

set_option maxHeartbeats 2000000 in
/-- **The lowest mode of the infinite lattice tends to one and its eigenvalue to `1/2`, with one logarithm.**  The proof is that of `FlatTriviality.mode_log`, with the eigenvalue. -/
theorem mode_log2 (RG : RGProf) {l b J a : ℕ → ℝ} (s : SeqLog l b J a) {N : ℕ → ℕ} (N1 : ∀ n, 1 ≤ N n) (grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ cube (N n)) (size : Tendsto (fun n => a n * N n) atTop atTop) :
    ∃ (w : ℕ → Site → ℝ) (σ : ℕ → ℝ) (U : ℝ) (δ : ℕ → ℝ), 0 ≤ U ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto σ atTop (𝓝 (1 / 2)) ∧
      ∀ᶠ n in atTop, IsLowInf (l n) (b n) (J n) (a n) (w n) (σ n) ∧ (∀ x, |w n x| ≤ U) ∧ ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * |w n x - 1| ≤ δ n := by
  classical
  have I0 := I4_pos
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨B, κ, e₀, D, _, B0, k0, e00, D1, _, hok⟩ := ok_evZ I
  obtain ⟨CL, a₁, a10, lk⟩ := lk_facts
  obtain ⟨_, a₂, _, a20, _, hv⟩ := vol_ev one_pos
  set U := 64 * B * (I4 + 1) with hU
  have U0 : 0 ≤ U := by positivity
  set E := Light1.EL B κ (I4 + 1) with hE
  have E0 : 0 ≤ E := by rw [hE]; unfold Light1.EL; positivity
  set F := 2 * U * (I4 + 1) / I4 + 4 * E / I4 * (1 + U ^ 2) with hF
  have F0 : 0 ≤ F := by rw [hF]; positivity
  set η : ℕ → ℝ := fun k => min e₀ (1 / 4) / ((k : ℝ) + 1) with hη
  have m0 : 0 < min e₀ (1 / 4) := lt_min e00 (by norm_num)
  have ηk : ∀ k : ℕ, 0 < η k ∧ η k ≤ min e₀ (1 / 4) := fun k => ⟨by simp only [hη]; positivity, div_le_self m0.le (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
  choose K κ0 a₀ κ00 a₀0 hT using fun k : ℕ => hok _ (ηk k).1 ((ηk k).2.trans (min_le_left _ _))
  -- all large cubes
  obtain ⟨k, kt, ev⟩ := diagN (P := fun n k => ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ D ∧
      (∃ K : ℝ, ∀ V : Finset Z4, (∀ x : Z4, a n * nrm x ≤ K → x ∈ V) → ∃ ρ : V → ℝ, OkZ B κ (I4 / 2) (I4 + 1) (l n) (2 * b n) (J n).toNNReal (a n) V (2 * η k) ζ ρ) ∧
      ∀ M : ℕ, N n ≤ M → ∀ (w : Site → ℝ) (τ : ℝ), IsLow (l n) (b n) (J n) (a n) (cube M) w τ →
      (∀ x ∈ cube M, w x ≤ U) ∧ ζ / 2 - ζ * (F * (2 * η k)) ≤ τ ∧ τ ≤ ζ / 2 + ζ * (F * (2 * η k)) ∧ ∑ x ∈ cube (N n), vS (a n) x * |w x - 1| ≤ E * (2 * η k)) fun k => by
    filter_upwards [grow (K k), s.small.eventually_le_const (κ00 k), s.lim.eventually_le_const (a₀0 k)] with n g1 h1 h2
    have c := crit_eq (s.quartic n) (s.crit n)
    obtain ⟨ζ, z0, h3, -, h5⟩ := hT k (mu := 2 * b n) (s.quartic n) (s.pos n) h2 (by rw [← c.1]; exact h1)
    refine ⟨ζ, z0, h3, ⟨K k, by rw [c.2]; exact h5⟩, fun M hM w τ L => ?_⟩
    have sub : cube (N n) ⊆ cube M := zb_sub hM
    obtain ⟨ρ, h6⟩ := h5 (cube M) fun x hx => sub (g1 x hx)
    rw [← c.2] at h6
    have e4 : 2 * η k ≤ 1 / 2 := by have := (ηk k).2.trans (min_le_right _ _); linarith
    obtain ⟨t0, t1, t2, t3⟩ := low_near (s.quartic n) (s.crit n).1.1 (s.pos n) B0 k0 e4 h6 L
    obtain ⟨f1, f2⟩ := abs_le.1 (low_eigen (s.quartic n) (s.crit n).1.1 (s.pos n) U0 E0 h6 L t0 t1 t2 t3)
    refine ⟨t2, by linarith, by linarith, (Finset.sum_le_sum_of_subset_of_nonneg sub fun x _ _ => ?_).trans t3⟩
    rw [vS_ms]; exact mul_nonneg (ms_pos (s.pos n) x).le (abs_nonneg _)
  -- the infinite lattice
  set δ : ℕ → ℝ := fun n => (U + 1) * (216 * 256 / (a n * N n) ^ 4) + E * (2 * η (k n)) with hδ
  obtain ⟨z, hz⟩ := ev.choice
  have h3 : Tendsto (fun n => η (k n)) atTop (𝓝 0) := by
    have := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp kt).const_mul (min e₀ (1 / 4)))
    rw [mul_zero] at this
    exact this.congr fun n => by simp only [hη, Function.comp]; ring
  have z1 : Tendsto z atTop (𝓝 1) := zeta_one (l := l) (mu := fun n => 2 * b n) (J := fun n => (J n).toNNReal) s.quartic (fun n => (crit_eq (s.quartic n) (s.crit n)).2) s.lim s.pos
    (hz.mono fun n h => h.1) (by simpa using h3.const_mul 2) (hz.mono fun n h => h.2.2.1) (unit_half RG s)
  have ev2 : ∀ᶠ n in atTop, ∃ q : (Site → ℝ) × ℝ, IsLowInf (l n) (b n) (J n) (a n) q.1 q.2 ∧ (∀ x, |q.1 x| ≤ U) ∧ (∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * |q.1 x - 1| ≤ δ n) ∧ |q.2 - z n / 2| ≤ D * (F * (2 * η (k n))) := by
    filter_upwards [hz, s.lim.eventually_le_const a10, s.lim.eventually_le_const a20] with n ⟨z0, zD, _, h1⟩ h2 h3
    have an := s.pos n
    have H := lk (s.quartic n) (s.crit n) an h2
    have hv2 : ∀ V : Finset Site, volL (a n) V ≤ I4 + 1 := fun V => by
      have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
      rw [ve]; exact (hv (a n) an h3 V).1
    obtain ⟨w, σ, g1, g2, g3, g4, g5⟩ := lowInf_ex an H (u₀ := fun _ => 1) U0 hv2 h1
    refine ⟨(w, σ), g1, fun x => by rw [abs_of_nonneg (g1.nonneg x)]; exact g2 x, fun S => ?_, ?_⟩
    swap
    · have := mul_le_mul_of_nonneg_right zD (mul_nonneg F0 (by linarith [(ηk (k n)).1] : 0 ≤ 2 * η (k n)))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have p0 : ∀ x, 0 ≤ vS (a n) x := fun x => by rw [vS_ms]; exact (ms_pos an x).le
    rw [← sum_cut S (cube (N n)), add_comm]
    refine add_le_add ?_ ((Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ => mul_nonneg (p0 x) (abs_nonneg _)).trans g5)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (vol_tail an (N1 n) S) (by linarith))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← vS_ms, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [g1.nonneg x], by linarith [g2 x]⟩) (p0 x)
  obtain ⟨p, hp⟩ := ev2.choice
  refine ⟨fun n => (p n).1, fun n => (p n).2, U, δ, U0, ?_, ?_, hp.mono fun n h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
  swap
  · have d : Tendsto (fun n => (p n).2 - z n / 2) atTop (𝓝 0) :=
      squeeze_zero_norm' (hp.mono fun n h => h.2.2.2) (by simpa using (((h3.const_mul 2).const_mul F).const_mul D))
    simpa using d.add (z1.div_const 2)
  have h2 : Tendsto (fun n => 216 * 256 / (a n * N n) ^ 4) atTop (𝓝 0) := ((tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp size).const_div_atTop _
  simpa using (h2.const_mul (U + 1)).add ((h3.const_mul 2).const_mul E)

end RealTime.Scale
