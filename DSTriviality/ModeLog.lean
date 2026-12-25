module

public import DSTriviality.BridgeLog
public import DSTriviality.ModeInf
public import DSTriviality.StatementSphereLog

/-!
# The lowest mode with one logarithm

If `(l/J²) log(1/a) → 0`, the critical two-point function on the sphere is close to `ζ` times the one of the free field, with a number `ζ` that is not known to tend to one (`ok_evZ`).  This number changes the lowest eigenvalue, but not the lowest mode.
`mode_near` is the argument for one kernel on a finite set: a kernel with the bounds of `OkZ` has a lowest mode that is close to `1`.  Not all row sums have to be close to `1/2`.  `mode_log` applies it to all large cubes, and to the infinite lattice.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

set_option maxHeartbeats 1000000

namespace DSTriviality.Light1
open Finset Propagator
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {G : ι → ι → ℝ}

/-- The distance of the lowest mode from `1`, in units of `e`. -/
noncomputable def EL (B κ V2 : ℝ) : ℝ := 2 * κ * (64 * B * V2) * (64 * B * V2 + 2) * V2

/-- **A lowest mode of a kernel whose rows are close to `1/2` on average is close to `1`.** -/
theorem mode_near [DecidableEq ι] (m0 : ∀ x, 0 < m x) (p : ∀ x y, 0 ≤ G x y) (sy : ∀ x y, G x y = G y x) {ρ : ι → ℝ} {e B κ V2 : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2) (B0 : 0 ≤ B) (k0 : 0 ≤ κ)
    (row : ∀ x, |2 * ∑ z, m z * G x z - 1| ≤ ρ x) (small : ∑ x, m x * ρ x ≤ e * ∑ x, m x) (three : ∀ x y, cmp m G (cmp m G G) x y ≤ B)
    (gap : ∀ f : ι → ℝ, ∑ x, m x * |f x - (∑ z, m z * f z) / ∑ z, m z| ≤ κ * (∑ x, m x * |f x - 2 * ∑ z, m z * (G x z * f z)| + ∑ x, m x * (ρ x * |f x|)))
    (v0 : 0 < ∑ x, m x) (v2 : ∑ x, m x ≤ V2) {u : ι → ℝ} {θ : ℝ} (u0 : ∀ x, 0 ≤ u x) (nu : ∑ x, m x * u x ^ 2 = ∑ x, m x) (ev : ∀ x, ∑ z, m z * (G x z * u z) = θ * u x)
    (mx : (∑ x, m x * ∑ z, m z * G x z) ≤ θ * ∑ x, m x) :
    1 / 4 ≤ θ ∧ θ ≤ 1 + (64 * B * V2) ^ 2 ∧ (∀ x, u x ≤ 64 * B * V2) ∧ ∑ x, m x * |u x - 1| ≤ EL B κ V2 * e := by
  set V := ∑ x, m x with hV
  set U := 64 * B * V2 with hU
  have V20 : 0 ≤ V2 := v0.le.trans v2
  have U0 : 0 ≤ U := by positivity
  have ρ0 : ∀ x, 0 ≤ ρ x := fun x => (abs_nonneg _).trans (row x)
  have t1 : 1 / 4 ≤ θ := by
    have h : ∑ x, m x * (1 - ρ x) ≤ 2 * ∑ x, m x * ∑ z, m z * G x z := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_left (show 1 - ρ x ≤ 2 * ∑ z, m z * G x z by linarith [(abs_le.1 (row x)).1]) (m0 x).le
      linarith
    have h2 : ∑ x, m x * (1 - ρ x) = V - ∑ x, m x * ρ x := by rw [hV, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.1 hc) v0
    have := mul_le_mul_of_nonneg_right e1 v0.le
    linarith
  set T := ∑ x, m x * u x with hT
  have T0 : 0 ≤ T := sum_nonneg fun x _ => mul_nonneg (m0 x).le (u0 x)
  have TV : T ≤ V := by
    have : ∑ x, m x * u x ≤ ∑ x, (m x * u x ^ 2 + m x) / 2 := sum_le_sum fun x _ => by nlinarith [mul_nonneg (m0 x).le (sq_nonneg (u x - 1))]
    rw [← sum_div, sum_add_distrib, nu] at this
    linarith
  have uU : ∀ x, u x ≤ U := fun x => by
    have a1 : ∀ x, ap m G u x = θ * u x := ev
    have a2 : ∀ x, ap m (cmp m G G) u x = θ ^ 2 * u x := fun x => by
      rw [← ap_ap, show ap m G u = fun z => θ * u z from funext a1, ap_smul, a1]; ring
    have a3 : ap m (cmp m G (cmp m G G)) u x = θ ^ 3 * u x := by
      rw [← ap_ap, show ap m (cmp m G G) u = fun z => θ ^ 2 * u z from funext a2, ap_smul, a1]; ring
    have c0 : ∀ x y, 0 ≤ cmp m G G x y := fun x y => sum_nonneg fun z _ => mul_nonneg (m0 z).le (mul_nonneg (p _ _) (p _ _))
    have h := (le_abs_self _).trans (ap_bd m0 three (fun x y => sum_nonneg fun z _ => mul_nonneg (m0 z).le (mul_nonneg (p _ _) (c0 _ _))) u x)
    rw [a3, L1_nonneg_eq u0] at h
    have h2 : B * T ≤ B * V2 := mul_le_mul_of_nonneg_left (TV.trans v2) B0
    have h3 : (1 / 4 : ℝ) ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ (by norm_num) t1 3
    have h4 := mul_le_mul_of_nonneg_right h3 (u0 x)
    rw [hU]; linarith
  -- the eigenvalue
  have ru : ∑ x, m x * (ρ x * |u x|) ≤ U * (e * V) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left small U0)
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [abs_of_nonneg (u0 x)]
    have := mul_le_mul_of_nonneg_left (uU x) (mul_nonneg (m0 x).le (ρ0 x))
    linarith
  have e1' : ∑ x, m x * |u x - 2 * ∑ z, m z * (G x z * u z)| = |1 - 2 * θ| * T := by
      rw [hT, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [ev, show u x - 2 * (θ * u x) = (1 - 2 * θ) * u x by ring, abs_mul, abs_of_nonneg (u0 x)]; ring
  have dev : ∑ x, m x * |u x - 2 * ∑ z, m z * (G x z * u z)| ≤ U * (e * V) := by
    have e2 : (1 - 2 * θ) * T = ∑ x, m x * ((1 - 2 * ∑ z, m z * G x z) * u x) := by
      have h := ap_symm (m := m) sy (fun _ => (1:ℝ)) u
      have h' : ∑ x, m x * (θ * u x) = ∑ x, m x * ((∑ z, m z * G x z) * u x) := by
        have a : ∀ x, ap m G u x = θ * u x := ev
        have b : ∀ x, ap m G (fun _ => (1:ℝ)) x = ∑ z, m z * G x z := fun x => by unfold ap; simp only [mul_one]
        simpa only [a, b, one_mul] using h
      have h2 : ∑ x, m x * (θ * u x) = θ * T := by rw [hT, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      have h3 : ∑ x, m x * ((1 - 2 * ∑ z, m z * G x z) * u x) = T - 2 * ∑ x, m x * ((∑ z, m z * G x z) * u x) := by
        rw [hT, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [h3, ← h', h2]; ring
    rw [e1', ← abs_of_nonneg T0, ← abs_mul, e2]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun x _ => ?_) ru)
    rw [abs_mul, abs_mul, abs_of_pos (m0 x), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (row x) (abs_nonneg _)) (m0 x).le
  have t2 : θ ≤ 1 + U ^ 2 := by
    have h1 : V ≤ U * T := by
      rw [← nu, hT, mul_sum]
      refine sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (uU x) (u0 x)) (m0 x).le
      linarith
    have Tp : 0 < T := by
      by_contra h
      have : T = 0 := le_antisymm (not_lt.1 h) T0
      rw [this] at h1; linarith
    rw [e1'] at dev
    have h2 : U * (e * V) ≤ U ^ 2 * T := by
      have a1 : e * V ≤ 1 * V := mul_le_mul_of_nonneg_right (by linarith) v0.le
      have := mul_le_mul_of_nonneg_left (a1.trans ((one_mul V).le.trans h1)) U0
      linarith
    have h3 := le_of_mul_le_mul_right (dev.trans h2) Tp
    linarith [(abs_le.1 h3).1, sq_nonneg U]
  set c := T / V with hc
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 1 := (div_le_one v0).2 TV
  have cT : T = c * V := by rw [hc]; field_simp
  set X := ∑ x, m x * |u x - c| with hX
  have Xb : X ≤ κ * (2 * U * (e * V)) := (gap u).trans (mul_le_mul_of_nonneg_left (by linarith) k0)
  -- the average
  have c2 : (1 - c) * V ≤ (U + 1) * X := by
    have h : ∑ x, m x * (u x - c) ^ 2 = V - c ^ 2 * V := by
      have : ∑ x, m x * (u x - c) ^ 2 = ∑ x, m x * u x ^ 2 - 2 * c * T + c ^ 2 * V := by
        rw [hT, hV, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this, nu, cT]; ring
    have h2 : ∑ x, m x * (u x - c) ^ 2 ≤ (U + 1) * X := by
      rw [hX, mul_sum]
      refine sum_le_sum fun x _ => ?_
      have : |u x - c| ≤ U + 1 := abs_le.2 ⟨by linarith [u0 x], by linarith [uU x]⟩
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (abs_nonneg (u x - c))) (m0 x).le
      rw [abs_mul_abs_self] at this; linarith
    have h3 : 0 ≤ c * (1 - c) * V := by have := sub_nonneg.2 c1; positivity
    linarith
  refine ⟨t1, t2, uU, ?_⟩
  calc ∑ x, m x * |u x - 1| ≤ ∑ x, (m x * |u x - c| + (1 - c) * m x) := sum_le_sum fun x _ => by
        have := abs_sub_le (u x) c 1
        rw [abs_sub_comm c 1, abs_of_nonneg (sub_nonneg.2 c1)] at this
        have := mul_le_mul_of_nonneg_left this (m0 x).le
        linarith
    _ = X + (1 - c) * V := by rw [sum_add_distrib, ← mul_sum]
    _ ≤ (U + 2) * X := by linarith
    _ ≤ (U + 2) * (κ * (2 * U * (e * V))) := mul_le_mul_of_nonneg_left Xb (by linarith)
    _ ≤ (U + 2) * (κ * (2 * U * (e * V2))) := by gcongr
    _ = EL B κ V2 * e := by unfold EL; rw [← hU]; ring

end DSTriviality.Light1

open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

namespace FlatTriviality

/-- `mode_near` for a region. -/
lemma low_near {l b J a B κ e ζ : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (e2 : e ≤ 1 / 2) {V : Finset Site} {ρ : V → ℝ} (H : OkZ B κ (I4 / 2) (I4 + 1) l (2 * b) J.toNNReal a V e ζ ρ)
    {u : Site → ℝ} {τ : ℝ} (L : IsLow l b J a V u τ) : 0 ≤ τ ∧ τ ≤ ζ * (1 + (64 * B * (I4 + 1)) ^ 2) ∧ (∀ x ∈ V, u x ≤ 64 * B * (I4 + 1)) ∧ ∑ x ∈ V, vS a x * |u x - 1| ≤ Light1.EL B κ (I4 + 1) * e := by
  have z0 := H.z0
  have Je : 0 < J.toNNReal := Real.toNNReal_pos.2 J0
  have ge : ∀ x y : V, Gz ζ l (2 * b) J.toNNReal a V x y = lowK l b J a V x.1 y.1 / ζ := fun x y => by
    unfold Gz
    rw [← S2S hl Je a0, ← low_Gs (b := b) hl J0 a0 V x y]
  have p : ∀ x y : V, 0 ≤ Gz ζ l (2 * b) J.toNNReal a V x y := fun x y => by
    unfold Gz; exact div_nonneg (Gs_nn hl a V _ _) z0.le
  have sy : ∀ x y : V, Gz ζ l (2 * b) J.toNNReal a V x y = Gz ζ l (2 * b) J.toNNReal a V y x := fun x y => by
    unfold Gz; rw [Gs_symm]
  obtain ⟨k, k1, -, -, k3⟩ := H.kk
  have k4 : 1 ≤ k ^ 4 := one_le_pow₀ k1
  have c : ∀ f : Site → ℝ, ∑ x : V, f x.1 = ∑ x ∈ V, f x := fun f => Finset.sum_coe_sort V f
  have vm := c (ms a)
  have ve : volL a V = ∑ x : V, ms a x.1 := volL_ms V
  have lam : ∀ g : Site → ℝ, ∀ x : V, ∑ z : V, ms a z.1 * (Gz ζ l (2 * b) J.toNNReal a V x z * g z.1) = (∑ z ∈ V, vS a z * (lowK l b J a V x.1 z * g z)) / ζ := fun g x => by
    rw [Finset.sum_div, ← c]
    exact Finset.sum_congr rfl fun z _ => by rw [ge, vS_ms]; ring
  obtain ⟨h1, h1', h2, h3⟩ := Light1.mode_near (m := fun x : V => ms a x.1) (G := Gz ζ l (2 * b) J.toNNReal a V) (u := fun x => u x.1) (θ := τ / ζ) (fun x => ms_pos a0 x.1) p sy H.e0 e2 B0 k0 H.row H.small
    (fun x y => le_trans (le_mul_of_one_le_left (Finset.sum_nonneg fun z _ => mul_nonneg (ms_pos a0 z.1).le (mul_nonneg (p _ _) (Finset.sum_nonneg fun w _ => mul_nonneg (ms_pos a0 w.1).le (mul_nonneg (p _ _) (p _ _))))) k4) (k3 x y))
    H.gap ((half_pos I4_pos).trans_le H.vol1) H.vol2 (fun x => L.nonneg x.1 x.2)
    (by rw [← ve, ← L.norm, ← c]; exact Finset.sum_congr rfl fun x _ => by rw [vS_ms])
    (fun x => by rw [lam u x, L.eigen x.1 x.2]; ring)
    (by
      have h := L.largest fun _ => 1
      have e1 : ∑ x ∈ V, vS a x * (1:ℝ) ^ 2 = ∑ x : V, ms a x.1 := by rw [← ve]; unfold volL; exact Finset.sum_congr rfl fun x _ => by rw [one_pow, mul_one]; rfl
      rw [e1] at h
      have e2 : ∑ x : V, ms a x.1 * ∑ z : V, ms a z.1 * Gz ζ l (2 * b) J.toNNReal a V x z = (∑ x ∈ V, vS a x * (1 * ∑ z ∈ V, vS a z * (lowK l b J a V x z * 1))) / ζ := by
        rw [Finset.sum_div, ← c]
        refine Finset.sum_congr rfl fun x _ => ?_
        have := lam (fun _ => 1) x
        simp only [mul_one] at this
        rw [this, vS_ms]; simp only [mul_one, one_mul]; ring
      rw [e2, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h z0.le)
  refine ⟨?_, by rwa [div_le_iff₀' z0] at h1', fun x hx => h2 ⟨x, hx⟩, ?_⟩
  · have := mul_nonneg (by linarith : 0 ≤ τ / ζ) z0.le
    rwa [div_mul_cancel₀ _ z0.ne'] at this
  · rw [← c fun x => vS a x * |u x - 1|]
    simpa only [vS_ms] using h3

/-- **The lowest mode of the infinite lattice tends to one, with one logarithm.** -/
theorem mode_log {l b J a : ℕ → ℝ} (s : SeqLog l b J a) {N : ℕ → ℕ} (N1 : ∀ n, 1 ≤ N n) (grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ cube (N n)) (size : Tendsto (fun n => a n * N n) atTop atTop) :
    ∃ (w : ℕ → Site → ℝ) (σ : ℕ → ℝ) (U : ℝ) (δ : ℕ → ℝ), 0 ≤ U ∧ Tendsto δ atTop (𝓝 0) ∧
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
  set η : ℕ → ℝ := fun k => min e₀ (1 / 4) / ((k : ℝ) + 1) with hη
  have m0 : 0 < min e₀ (1 / 4) := lt_min e00 (by norm_num)
  have ηk : ∀ k : ℕ, 0 < η k ∧ η k ≤ min e₀ (1 / 4) := fun k => ⟨by simp only [hη]; positivity, div_le_self m0.le (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
  choose K κ0 a₀ κ00 a₀0 hT using fun k : ℕ => hok _ (ηk k).1 ((ηk k).2.trans (min_le_left _ _))
  -- all large cubes
  obtain ⟨k, kt, ev⟩ := diagN (P := fun n k => ∀ M : ℕ, N n ≤ M → ∀ (w : Site → ℝ) (τ : ℝ), IsLow (l n) (b n) (J n) (a n) (cube M) w τ →
      (∀ x ∈ cube M, w x ≤ U) ∧ 0 ≤ τ ∧ τ ≤ D * (1 + U ^ 2) ∧ ∑ x ∈ cube (N n), vS (a n) x * |w x - 1| ≤ E * (2 * η k)) fun k => by
    filter_upwards [grow (K k), s.small.eventually_le_const (κ00 k), s.lim.eventually_le_const (a₀0 k)] with n g1 h1 h2 M hM w τ L
    have c := crit_eq (s.quartic n) (s.crit n)
    obtain ⟨ζ, -, h3, -, h5⟩ := hT k (mu := 2 * b n) (s.quartic n) (s.pos n) h2 (by rw [← c.1]; exact h1)
    have sub : cube (N n) ⊆ cube M := zb_sub hM
    obtain ⟨ρ, h6⟩ := h5 (cube M) fun x hx => sub (g1 x hx)
    rw [← c.2] at h6
    obtain ⟨t0, t1, t2, t3⟩ := low_near (s.quartic n) (s.crit n).1.1 (s.pos n) B0 k0 (by have := (ηk k).2.trans (min_le_right _ _); linarith) h6 L
    refine ⟨t2, t0, t1.trans (mul_le_mul_of_nonneg_right h3 (by positivity)), (Finset.sum_le_sum_of_subset_of_nonneg sub fun x _ _ => ?_).trans t3⟩
    rw [vS_ms]; exact mul_nonneg (ms_pos (s.pos n) x).le (abs_nonneg _)
  -- the infinite lattice
  set δ : ℕ → ℝ := fun n => (U + 1) * (216 * 256 / (a n * N n) ^ 4) + E * (2 * η (k n)) with hδ
  have ev2 : ∀ᶠ n in atTop, ∃ q : (Site → ℝ) × ℝ, IsLowInf (l n) (b n) (J n) (a n) q.1 q.2 ∧ (∀ x, |q.1 x| ≤ U) ∧ ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * |q.1 x - 1| ≤ δ n := by
    filter_upwards [ev, s.lim.eventually_le_const a10, s.lim.eventually_le_const a20] with n h1 h2 h3
    have an := s.pos n
    have H := lk (s.quartic n) (s.crit n) an h2
    have hv2 : ∀ V : Finset Site, volL (a n) V ≤ I4 + 1 := fun V => by
      have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
      rw [ve]; exact (hv (a n) an h3 V).1
    obtain ⟨w, σ, g1, g2, -, -, g5⟩ := lowInf_ex an H (u₀ := fun _ => 1) U0 hv2 h1
    refine ⟨(w, σ), g1, fun x => by rw [abs_of_nonneg (g1.nonneg x)]; exact g2 x, fun S => ?_⟩
    have p0 : ∀ x, 0 ≤ vS (a n) x := fun x => by rw [vS_ms]; exact (ms_pos an x).le
    rw [← sum_cut S (cube (N n)), add_comm]
    refine add_le_add ?_ ((Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ => mul_nonneg (p0 x) (abs_nonneg _)).trans g5)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (vol_tail an (N1 n) S) (by linarith))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← vS_ms, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [g1.nonneg x], by linarith [g2 x]⟩) (p0 x)
  obtain ⟨p, hp⟩ := ev2.choice
  refine ⟨fun n => (p n).1, fun n => (p n).2, U, δ, U0, ?_, hp⟩
  have h2 : Tendsto (fun n => 216 * 256 / (a n * N n) ^ 4) atTop (𝓝 0) := ((tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp size).const_div_atTop _
  have h3 : Tendsto (fun n => η (k n)) atTop (𝓝 0) := by
    have := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp kt).const_mul (min e₀ (1 / 4)))
    rw [mul_zero] at this
    exact this.congr fun n => by simp only [hη, Function.comp]; ring
  simpa using (h2.const_mul (U + 1)).add ((h3.const_mul 2).const_mul E)

end FlatTriviality
