module

public import DSTriviality.BridgeInf
public import DSTriviality.BridgeLow

/-!
# Tools for the other modes in large regions

`grow_sq`: `log ⟨exp (t (h, φ))⟩ / t²` decreases in `t > 0`, by the GHS inequality.
`quart_grow`: for the quartic law this quotient tends to zero.
`vol_tail`: the volume of the sphere outside a cube.
`low_sup`: the lowest mode is bounded.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

set_option maxHeartbeats 1000000

namespace DSTriviality.PhiFour

open Src (lin four_phi4 st)
open Spin (phi4 phi4_law)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ}

/-- The magnetisation is concave in the strength of the source. -/
lemma mH_scale (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ} (hK : EntryNonneg K) {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) {T s : ℝ} (T1 : 1 ≤ T) (s0 : 0 ≤ s) (x : ι) :
    mH lam b K ((T * s) • h) x ≤ T * mH lam b K (s • h) x := by
  have L := phi4_law (l := 1 / 4) (by norm_num) 0
  have hK' : ∀ x y, x ≠ y → 0 ≤ K x y := fun x y _ => hK x y
  set k : ι → ℝ := fun x => cU lam x * h x with hk
  set ν := fun s : ℝ => st (phi4 (1 / 4) 0) (KU lam b K) (0 + s • k) with hν
  have k0 : ∀ x, 0 ≤ k x := fun x => mul_nonneg (cU_pos hl x).le (h0 x)
  have d := fun s => Src.mn_deriv L (KU lam b K) 0 k x s
  have e : ∀ s, mH lam b K (s • h) x = cU lam x * Src.mn (ν s) x := fun s => by
    unfold mH; rw [avH_st hl, integral_const_mul]
    have : (fun x => cU lam x * (s • h) x) = 0 + s • k := by ext y; simp only [hk, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; rfl
  have z0 : Src.mn (ν 0) x = 0 := by
    have o : mH lam b K 0 x = 0 := by unfold mH; rw [avH_zero hl]; exact avg_odd lam b K fun _ => rfl
    have := e 0
    rw [zero_smul, o] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (cU_pos hl x).ne'
  have T0 : 0 ≤ T := zero_le_one.trans T1
  have dT : ∀ r, HasDerivAt (fun r => Src.mn (ν (T * r)) x - T * Src.mn (ν r) x) (T * (∑ z, k z * Src.cv (ν (T * r)) x z - ∑ z, k z * Src.cv (ν r) x z)) r := fun r => by
    have h1 := (d (T * r)).comp r ((hasDerivAt_id r).const_mul T)
    refine (h1.sub ((d r).const_mul T)).congr_deriv ?_
    simp only [hν]; ring
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) s) (fun r _ => (dT r).continuousAt.continuousWithinAt) (fun r _ => (dT r).differentiableAt.differentiableWithinAt) fun r hr => by
    rw [interior_Icc] at hr
    rw [(dT r).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos T0 (sub_nonpos.2 (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (k0 z)))
    refine Src.ghs_cov L (four_phi4 (by norm_num) 0) (KU_nn (b := b) hl hK' h0) (fun y => ?_) (fun y => ?_) x z
    · simpa using mul_nonneg hr.1.le (k0 y)
    · simp only [zero_add, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.1.le T1) (k0 y)
  have m := anti (Set.left_mem_Icc.2 s0) (Set.right_mem_Icc.2 s0) s0
  simp only [mul_zero, z0, sub_zero] at m
  rw [e, e]
  have := mul_le_mul_of_nonneg_left m (cU_pos hl x).le
  linarith

/-- **Growth of exponential moments.** -/
theorem grow_sq (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ} (hK : EntryNonneg K) {h : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) {T L : ℝ} (T1 : 1 ≤ T) (hL : avg lam b K (fun φ => Real.exp (lin h φ)) ≤ Real.exp L) :
    avg lam b K (fun φ => Real.exp (T * lin h φ)) ≤ Real.exp (T ^ 2 * L) := by
  set F : ℝ → ℝ := fun s => Real.log (ZH lam b K (0 + s • h)) with hF
  have d : ∀ s, HasDerivAt F (∑ z, h z * mH lam b K (0 + s • h) z) s := fun s => log_ZH (b := b) (K := K) hl 0 h s
  have T0 : 0 ≤ T := zero_le_one.trans T1
  have dT : ∀ r, HasDerivAt (fun r => F (T * r) - T ^ 2 * F r) (T * ∑ z, h z * (mH lam b K ((T * r) • h) z - T * mH lam b K (r • h) z)) r := fun r => by
    have h1 := (d (T * r)).comp r ((hasDerivAt_id r).const_mul T)
    refine (h1.sub ((d r).const_mul (T ^ 2))).congr_deriv ?_
    simp only [zero_add, mul_sub, Finset.sum_sub_distrib]
    have : ∑ z, h z * (T * mH lam b K (r • h) z) = T * ∑ z, h z * mH lam b K (r • h) z := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) 1) (fun r _ => (dT r).continuousAt.continuousWithinAt) (fun r _ => (dT r).differentiableAt.differentiableWithinAt) fun r hr => by
    rw [interior_Icc] at hr
    rw [(dT r).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos T0 (Finset.sum_nonpos fun z _ => mul_nonpos_of_nonneg_of_nonpos (h0 z) (sub_nonpos.2 (mH_scale hl hK h0 T1 hr.1.le z)))
  have m := anti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have p0 := part_pos (b := b) hl K
  have z0 : ZH lam b K 0 = ∫ φ, weight lam b K φ := by unfold ZH; simp [lin]
  simp only [hF, mul_one, mul_zero, zero_smul, add_zero, zero_add, one_smul, z0] at m
  have e : ∀ k : ι → ℝ, avg lam b K (fun φ => Real.exp (lin k φ)) = ZH lam b K k / ∫ φ, weight lam b K φ := fun k => rfl
  have ez : ∀ k : ι → ℝ, Real.log (avg lam b K fun φ => Real.exp (lin k φ)) = Real.log (ZH lam b K k) - Real.log (∫ φ, weight lam b K φ) := fun k => by
    rw [e, Real.log_div (ZH_pos hl _).ne' p0.ne']
  have pp : ∀ k : ι → ℝ, 0 < avg lam b K fun φ => Real.exp (lin k φ) := fun k => by rw [e]; exact div_pos (ZH_pos hl _) p0
  have hL' := (Real.log_le_iff_le_exp (pp h)).2 hL
  have eT : ∀ φ : ι → ℝ, T * lin h φ = lin (T • h) φ := fun φ => (Src.lin_smul _ _ _).symm
  simp only [eT]
  rw [← Real.log_le_iff_le_exp (pp _), ez]
  rw [ez] at hL'
  have := mul_le_mul_of_nonneg_left hL' (sq_nonneg T)
  nlinarith

end DSTriviality.PhiFour

open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos)
open GS (nphi nphi_law)

namespace FlatTriviality

/-- The exponential moments of the quartic law grow slower than those of any Gaussian law. -/
lemma quart_grow (κ : ℝ) {δ : ℝ} (δ0 : 0 < δ) : ∃ t : ℝ, 1 ≤ t ∧ meanL κ (fun y => Real.exp (t * y)) + 1 ≤ Real.exp (δ * t ^ 2) := by
  have I0 := I4_pos
  set c := 1 / (2 * δ) with hc
  have c0 : 0 < c := by positivity
  set K := qav I4 (κ * I4) fun y => Real.exp (c * y ^ 2) with hK
  have int : Integrable fun y => Real.exp (c * y ^ 2) * QuarticLaw.q I4 (κ * I4) y := (q_int1 I0 (κ * I4 - 2 * c)).congr (ae_of_all _ fun y => by
    unfold QuarticLaw.q; dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have Z := q_tot I0 (κ * I4)
  have b : ∀ t : ℝ, meanL κ (fun y => Real.exp (t * y)) ≤ Real.exp (δ / 2 * t ^ 2) * K := fun t => by
    have e : meanL κ (fun y => Real.exp (t * y)) = qav I4 (κ * I4) fun y => Real.exp (t * y) := by rw [meanL_eq]
    rw [e, hK]
    unfold qav
    rw [← mul_div_assoc, ← integral_const_mul]
    refine div_le_div_of_nonneg_right (integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (Real.exp_pos _).le (QuarticLaw.q_pos _ _ _).le) (int.const_mul _) (ae_of_all _ fun y => ?_)) Z.le
    dsimp only
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (QuarticLaw.q_pos _ _ _).le
    have : δ / 2 * t ^ 2 + c * y ^ 2 - t * y = (δ * t - y) ^ 2 / (2 * δ) := by rw [hc]; field_simp; ring
    have : 0 ≤ (δ * t - y) ^ 2 / (2 * δ) := by positivity
    linarith
  have K0 : 0 ≤ K := div_nonneg (integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (QuarticLaw.q_pos _ _ _).le) Z.le
  refine ⟨1 + 2 * (K + 1) / δ, le_add_of_nonneg_right (by positivity), ?_⟩
  set t := 1 + 2 * (K + 1) / δ with ht
  have t1 : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have h1 : K + 1 ≤ δ / 2 * t ^ 2 := by
    have : K + 1 ≤ δ / 2 * t := by rw [ht, mul_add, mul_one]; have : δ / 2 * (2 * (K + 1) / δ) = K + 1 := by field_simp
                                   linarith
    exact this.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have h2 : K + 1 ≤ Real.exp (δ / 2 * t ^ 2) := h1.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have h3 : 1 ≤ Real.exp (δ / 2 * t ^ 2) := Real.one_le_exp (by positivity)
  calc _ ≤ Real.exp (δ / 2 * t ^ 2) * K + Real.exp (δ / 2 * t ^ 2) := add_le_add (b t) h3
    _ = Real.exp (δ / 2 * t ^ 2) * (K + 1) := by ring
    _ ≤ Real.exp (δ / 2 * t ^ 2) * Real.exp (δ / 2 * t ^ 2) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The volume of the sphere outside a cube. -/
lemma vol_tail {a : ℝ} (a0 : 0 < a) {N : ℕ} (hN : 1 ≤ N) (V : Finset Z4) : ∑ x ∈ V \ zb N, ms a x ≤ 216 * 256 / (a * N) ^ 4 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  set c : ℝ := 216 * 256 / (a ^ 4 * N ^ 3) with hc
  have c0 : 0 < c := by positivity
  have m : ∀ (k : ℕ) (x : Z4), x ∉ zb k → ms a x ≤ 256 / (a ^ 4 * ((k : ℝ) + 1) ^ 8) := fun k x hx => by
    have hk : (k : ℝ) + 1 ≤ nrm x := by
      have : k + 1 ≤ nrm x := by by_contra h; exact hx (mem_zb.2 (by omega))
      exact_mod_cast this
    have k0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have w := W_far a0 (v := x) (t := a * ((k : ℝ) + 1)) (by positivity) (mul_le_mul_of_nonneg_left hk a0.le)
    have := pow_le_pow_left₀ (W_pos _).le w 4
    calc ms a x = a ^ 4 * W (pt a x) ^ 4 := rfl
      _ ≤ a ^ 4 * (4 / (a * ((k : ℝ) + 1)) ^ 2) ^ 4 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp; norm_num
  have aux : ∀ A B D : Prop, (A → B) → (B → D) → ((D ∧ ¬A) ↔ ((B ∧ ¬A) ∨ (D ∧ ¬B))) := fun A B D h1 h2 => by tauto
  have st : ∀ M : ℕ, N ≤ M → ∑ x ∈ zb M \ zb N, ms a x ≤ c * (1 / N - 1 / M) := fun M hM => by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have k1 : (N : ℝ) ≤ k := by exact_mod_cast hk
      have k0 : (0 : ℝ) < k := N0.trans_le k1
      have e : zb (k + 1) \ zb N = (zb k \ zb N) ∪ (zb (k + 1) \ zb k) := by
        ext x
        have h1 : x ∈ zb N → x ∈ zb k := fun h => zb_sub hk h
        have h2 : x ∈ zb k → x ∈ zb (k + 1) := fun h => zb_sub (Nat.le_succ k) h
        rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff]
        exact aux _ _ _ h1 h2
      have dj : Disjoint (zb k \ zb N) (zb (k + 1) \ zb k) := Finset.disjoint_left.2 fun x h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
      rw [e, Finset.sum_union dj]
      have s2 : ∑ x ∈ zb (k + 1) \ zb k, ms a x ≤ c * (1 / k - 1 / ((k + 1 : ℕ) : ℝ)) := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun x hx => m k x (Finset.mem_sdiff.1 hx).2).trans ?_
        rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (Flat.shell_card k) (by positivity)).trans ?_
        push_cast
        have e1 : c * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 216 * 256 / a ^ 4 * (1 / (N ^ 3 * (k * ((k : ℝ) + 1)))) := by rw [hc]; field_simp; ring
        have e2 : 216 * ((k : ℝ) + 1) ^ 3 * (256 / (a ^ 4 * ((k : ℝ) + 1) ^ 8)) = 216 * 256 / a ^ 4 * (1 / ((k : ℝ) + 1) ^ 5) := by field_simp
        rw [e1, e2]
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)
        have q1 : (N : ℝ) ^ 3 ≤ ((k : ℝ) + 1) ^ 3 := pow_le_pow_left₀ N0.le (by linarith) 3
        calc (N : ℝ) ^ 3 * (k * ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1) ^ 3 * (((k : ℝ) + 1) * ((k : ℝ) + 1)) := mul_le_mul q1 (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)
          _ = _ := by ring
      have : c * (1 / N - 1 / ((k + 1 : ℕ) : ℝ)) = c * (1 / N - 1 / k) + c * (1 / k - 1 / ((k + 1 : ℕ) : ℝ)) := by ring
      linarith
  obtain ⟨M, hM⟩ := (zb_exh.eventually_ge_atTop V).exists
  have M1 : V ⊆ zb (max N M) := hM.trans (zb_sub (le_max_right _ _))
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff M1 (Finset.Subset.refl _)) fun x _ _ => (ms_pos a0 x).le).trans ((st _ (le_max_left _ _)).trans ?_)
  calc c * (1 / N - 1 / (max N M : ℕ)) ≤ c * (1 / N) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) c0.le
    _ = _ := by rw [hc]; field_simp

/-- A lowest mode is bounded. -/
lemma low_sup {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) : ∃ B a₀ : ℝ, 0 < B ∧ 0 < a₀ ∧
    ∀ {l b J a τ : ℝ} {V : Finset Site} {u : Site → ℝ}, 0 < l → Critical (phiSpin l b) J → 0 < a → a ≤ a₀ → 1 / 4 ≤ τ → IsLow l b J a V u τ → ∀ x ∈ V, u x ≤ B := by
  have I0 := I4_pos
  obtain ⟨S, a1, S0, a10, a11, hS⟩ := pow_sum (C := C)
  obtain ⟨r3, a3, r30, a30, a31, h3⟩ := vol_ev one_pos
  set T := 8 * S + 1 with hT
  have T0 : 0 < T := by positivity
  refine ⟨8 * T ^ 2 * (I4 + 1), min a1 a3, by positivity, lt_min a10 a30, fun {l b J a τ V u} hl hJ a0 ha hτ L x hx => ?_⟩
  have J0 : 0 < J := hJ.1.1
  have J0' : 0 < J.toNNReal := Real.toNNReal_pos.2 J0
  have cr := (crit_eq hl hJ).2
  obtain ⟨y, hy, my⟩ := Finset.exists_max_image V u ⟨x, hx⟩
  have uy0 := L.nonneg y hy
  have vm : ∀ z, vS a z = ms a z := fun z => vS_ms z
  have lk : ∀ z ∈ V, lowK l b J a V y z = Gs l (2 * b) J.toNNReal a V y z := fun z hz => by
    rw [low_Gs hl J0 a0 V ⟨y, hy⟩ ⟨z, hz⟩]; exact S2S hl J0' a0 V _ _
  have h := hold_t (V := V) (m := ms a) (G := Gs l (2 * b) J.toNNReal a V y) (d := u) (D := u y) (fun z => (ms_pos a0 z).le) (fun z => Gs_nn hl a V y z) T0
    (hS hl (by rw [cr]; exact I hl _) a0 (ha.trans (min_le_left _ _)) V y) uy0 fun z hz => by rw [abs_of_nonneg (L.nonneg z hz)]; exact my z hz
  have e : ∑ z ∈ V, ms a z * (Gs l (2 * b) J.toNNReal a V y z * |u z|) = τ * u y := by
    rw [← L.eigen y hy]
    exact Finset.sum_congr rfl fun z hz => by rw [vm, lk z hz, abs_of_nonneg (L.nonneg z hz)]
  rw [e] at h
  have vol : volL a V = ∑ z ∈ V, ms a z := by unfold volL; simp only [ms_cf]
  have vl : volL a V ≤ I4 + 1 := by rw [vol]; exact (h3 a a0 (ha.trans (min_le_right _ _)) V).1
  have l1 : ∑ z ∈ V, ms a z * |u z| ≤ I4 + 1 := by
    have k : ∀ z ∈ V, ms a z * |u z| ≤ 1 / 2 * ms a z + 1 / 2 * (vS a z * u z ^ 2) := fun z _ => by
      rw [vm]
      have : |u z| ≤ 1 / 2 + 1 / 2 * u z ^ 2 := by nlinarith [sq_nonneg (|u z| - 1), sq_abs (u z)]
      have := mul_le_mul_of_nonneg_left this (ms_pos a0 z).le
      linarith
    refine (Finset.sum_le_sum k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, L.norm, ← vol]; linarith
  have h1 := mul_le_mul_of_nonneg_left l1 (sq_nonneg T)
  have h2 : u y * S / T ≤ u y / 8 := by
    rw [div_le_div_iff₀ T0 (by norm_num)]
    have : u y * S * 8 = u y * (8 * S) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) uy0
  have h3 := mul_le_mul_of_nonneg_right hτ uy0
  refine (my x hx).trans ?_
  linarith

/-- From sequences of regions to all regions. -/
lemma unif {N : ℕ → ℕ} {F : ℕ → Finset Site → ℝ} {L : ℝ} (h : ∀ Λ : ℕ → Finset Site, (∀ n, cube (N n) ⊆ Λ n) → Tendsto (fun n => F n (Λ n)) atTop (𝓝 L)) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |F n Λ - L| < ε := by
  classical
  have c : ∀ n, ∃ Λ : Finset Site, cube (N n) ⊆ Λ ∧ ((∃ Λ' : Finset Site, cube (N n) ⊆ Λ' ∧ ¬ |F n Λ' - L| < ε) → ¬ |F n Λ - L| < ε) := fun n => by
    by_cases k : ∃ Λ' : Finset Site, cube (N n) ⊆ Λ' ∧ ¬ |F n Λ' - L| < ε
    · obtain ⟨Λ', h1, h2⟩ := k; exact ⟨Λ', h1, fun _ => h2⟩
    · exact ⟨_, Finset.Subset.refl _, fun k' => (k k').elim⟩
  choose Λ h1 h2 using c
  filter_upwards [Metric.tendsto_nhds.1 (h Λ h1) ε ε0] with n hn Λ' hΛ'
  by_contra k
  exact h2 n ⟨Λ', hΛ', k⟩ (by rwa [Real.dist_eq] at hn)

end FlatTriviality
