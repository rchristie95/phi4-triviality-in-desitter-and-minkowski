module

public import DSTriviality.RegionAbs
public import DSTriviality.BridgeModes
public import DSTriviality.BubGrow

/-!
# A light field on the sphere in a cube and in any larger region

`RegionAbs.lean` for the lattice models on the sphere.  The couplings between the cube `[-N, N]⁴` and the rest have the sum `O(1/(a² N))`.  The bounds do not depend on the larger region.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos)
open DSTriviality.Light1 (vb)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- `∫_V ρ χ`. -/
noncomputable def Lf (J a : ℝ) (V : Finset Site) (ρ : Site → ℝ) (φ : Site → ℝ) : ℝ := ∑ x ∈ V, vS a x * (ρ x * chiL J a φ x)

open scoped Classical in
/-- Neighbours. -/
lemma nn_eight (V : Finset Z4) (x : Z4) : ((V.filter fun y => Spin.nn x y).card : ℝ) ≤ 8 := by
  classical
  have h : V.filter (fun y => Spin.nn x y) ⊆ (Finset.univ : Finset (Fin 4 × Bool)).image fun p => Function.update x p.1 (x p.1 + if p.2 then 1 else -1) := fun y hy => by
    obtain ⟨j, h, k⟩ := (Finset.mem_filter.1 hy).2
    have u : ∀ c : ℤ, y j = x j + c → Function.update x j (x j + c) = y := fun c hc => by
      ext i
      by_cases e : i = j
      · subst e; rw [Function.update_self, hc]
      · rw [Function.update_of_ne e, k i e]
    rcases h with h | h
    · exact Finset.mem_image.2 ⟨(j, false), Finset.mem_univ _, u (-1) (by omega)⟩
    · exact Finset.mem_image.2 ⟨(j, true), Finset.mem_univ _, u 1 (by omega)⟩
  have c := (Finset.card_le_card h).trans Finset.card_image_le
  have : (Finset.univ : Finset (Fin 4 × Bool)).card = 8 := by decide
  rw [this] at c
  exact_mod_cast c

lemma nn_nrm' {x y : Z4} (h : Spin.nn x y) : nrm y ≤ nrm x + 1 := by
  obtain ⟨j, h, k⟩ := h
  refine Current.nrm_le.2 fun i => ?_
  have hi := le_nrm x i
  by_cases e : i = j
  · subst e; omega
  · rw [← k i e]; omega

/-- **The couplings between a cube and the rest.** -/
lemma cross_sum {J : ℝ≥0} (J0 : 0 < J) {a : ℝ} (a0 : 0 < a) {N : ℕ} (hN : 1 ≤ N) (V : Finset Z4) :
    ∑ z : V, ∑ z' : V, (if (z.1 ∈ zb N ↔ z'.1 ∈ zb N) then 0 else JS J a V z z') ≤ 2 ^ 16 / (a ^ 2 * N) := by
  classical
  have J0' : (0 : ℝ) < J := by exact_mod_cast J0
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have aN : 0 < a * N := mul_pos a0 N0
  set c : ℝ := a ^ 2 * (4 / (a * N) ^ 2 * (4 / (a * N) ^ 2)) with hc
  have c0 : 0 ≤ c := by positivity
  set S := zb N \ zb (N - 1) with hS
  have cS' : ((S.card : ℕ) : ℝ) ≤ 216 * N ^ 3 := by
    have := Flat.shell_card (N - 1)
    rw [show N - 1 + 1 = N by omega] at this
    refine this.trans (le_of_eq ?_)
    rw [show ((N - 1 : ℕ) : ℝ) + 1 = N by rw [← Nat.cast_add_one]; congr 1; omega]
  -- one direction
  have one : ∀ z z' : Z4, z ∈ zb N → z' ∉ zb N → fl J z z' * (cS J a z * cS J a z') ≤ if z ∈ S ∧ Spin.nn z z' then c else 0 := fun z z' h h' => by
    by_cases n : Spin.nn z z'
    · have h1 := mem_zb.1 h
      have h2 : N < nrm z' := by by_contra k; exact h' (mem_zb.2 (not_lt.1 k))
      have h3 := nn_nrm' n
      have zS : z ∈ S := Finset.mem_sdiff.2 ⟨h, fun k => by have := mem_zb.1 k; omega⟩
      rw [ite_eq_left ⟨zS, n⟩, cS_mul]
      unfold fl; rw [ite_eq_left n]
      have w1 := W_far a0 (v := z) aN (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : N ≤ nrm z)) a0.le)
      have w2 := W_far a0 (v := z') aN (mul_le_mul_of_nonneg_left (by exact_mod_cast h2.le) a0.le)
      rw [mul_div_cancel₀ _ J0'.ne']
      exact mul_le_mul_of_nonneg_left (mul_le_mul w1 w2 (W_pos _).le (by positivity)) (sq_nonneg a)
    · unfold fl; rw [ite_eq_right n, zero_mul]; split_ifs; exacts [c0, le_rfl]
  have dir : ∑ z ∈ V, ∑ z' ∈ V, (if z ∈ S ∧ Spin.nn z z' then c else 0) ≤ 216 * N ^ 3 * (8 * c) := by
    calc _ ≤ ∑ z ∈ V, if z ∈ S then 8 * c else 0 := Finset.sum_le_sum fun z _ => by
          by_cases h : z ∈ S
          · simp only [h, true_and, ite_true]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (nn_eight V z) c0
          · simp [h]
      _ = ((V.filter (· ∈ S)).card : ℝ) * (8 * c) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ cS') (by positivity)
          exact_mod_cast Finset.card_le_card fun z hz => (Finset.mem_filter.1 hz).2
  have bd : ∀ z z' : V, (if (z.1 ∈ zb N ↔ z'.1 ∈ zb N) then 0 else JS J a V z z') ≤ (if z.1 ∈ S ∧ Spin.nn z.1 z'.1 then c else 0) + if z'.1 ∈ S ∧ Spin.nn z'.1 z.1 then c else 0 := fun z z' => by
    have p : ∀ z z' : Z4, 0 ≤ if z ∈ S ∧ Spin.nn z z' then c else 0 := fun z z' => by split_ifs; exacts [c0, le_rfl]
    by_cases h : z.1 ∈ zb N <;> by_cases h' : z'.1 ∈ zb N
    · simp only [h, h', ite_true]; exact add_nonneg (p _ _) (p _ _)
    · simp only [h, h', iff_false, not_true_eq_false, ite_false]
      exact (one z.1 z'.1 h h').trans (le_add_of_nonneg_right (p _ _))
    · simp only [h, h', false_iff, not_true_eq_false, ite_false]
      have := one z'.1 z.1 h' h
      rw [(JS_symm J a V).apply z z' |>.symm]
      exact this.trans (le_add_of_nonneg_left (p _ _))
    · simp only [h, h', ite_true]; exact add_nonneg (p _ _) (p _ _)
  have conv : ∀ F : Z4 → Z4 → ℝ, ∑ z : V, ∑ z' : V, F z.1 z'.1 = ∑ z ∈ V, ∑ z' ∈ V, F z z' := fun F => by
    rw [← Finset.sum_coe_sort V]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_coe_sort V fun z' => F z.1 z'
  calc _ ≤ ∑ z : V, ∑ z' : V, ((if z.1 ∈ S ∧ Spin.nn z.1 z'.1 then c else 0) + if z'.1 ∈ S ∧ Spin.nn z'.1 z.1 then c else 0) := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => bd z z'
    _ = 2 * ∑ z ∈ V, ∑ z' ∈ V, (if z ∈ S ∧ Spin.nn z z' then c else 0) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun z z' : V => if z'.1 ∈ S ∧ Spin.nn z'.1 z.1 then c else 0), conv fun z z' => if z ∈ S ∧ Spin.nn z z' then c else 0]; ring
    _ ≤ 2 * (216 * N ^ 3 * (8 * c)) := by linarith
    _ = 55296 / (a ^ 2 * N) := by rw [hc]; field_simp; norm_num
    _ ≤ _ := by gcongr; norm_num

section one
variable {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a)
include hl J0 a0

lemma vb_diag (V : Finset Z4) (A : ℝ) : vb (fun x : V => ms a x.1) (fun _ => 0) A 0 = Matrix.diagonal fun x : V => A * ms a x.1 := by
  ext x y; unfold vb; rw [Matrix.of_apply, Matrix.diagonal_apply]; simp

/-- The model in the whole region. -/
lemma to_all (V : Finset Z4) (A : ℝ) (F : (Site → ℝ) → ℝ) : gibbsK (phiSpin l b) (siteK J a (2 - A)) V F =
    avg (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) fun χ => F (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) := by
  rw [to_avg hl J0 a0 V A (fun _ => 0), vb_diag hl J0 a0]

/-- The model in the part, in the variables of the whole region. -/
lemma to_part {U V : Finset Z4} (h : U ⊆ V) (A : ℝ) (F : (Site → ℝ) → ℝ) : gibbsK (phiSpin l b) (siteK J a (2 - A)) U F =
    avg (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (Rg.K0 (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ U) A) fun χ => F (Phi4.ext U fun x => cS J.toNNReal a x.1 * χ ⟨x.1, h x.2⟩) := by
  classical
  have hJ : 0 < J.toNNReal := Real.toNNReal_pos.2 J0
  set e : U ↪ V := ⟨fun x => ⟨x.1, h x.2⟩, fun x y k => Subtype.ext (congrArg (fun z : V => z.1) k)⟩ with he
  have me : ∀ x : V, x ∈ Finset.univ.map e ↔ x.1 ∈ U := fun x => by
    rw [Finset.mem_map]
    exact ⟨fun ⟨y, _, k⟩ => k ▸ y.2, fun k => ⟨⟨x.1, k⟩, Finset.mem_univ _, rfl⟩⟩
  -- both sides for a general function, first the coupling in the variables of the sphere
  have kk : KK (Dom.res (siteK J a (2 - A)) V) (fun x : V => cS J.toNNReal a x.1) = JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1 := by
    ext x y
    rw [Matrix.add_apply, Matrix.diagonal_apply]
    have JJ : ((J.toNNReal : ℝ≥0) : ℝ) = J := Real.coe_toNNReal _ J0.le
    change siteK J a (2 - A) x.1 y.1 * (cS J.toNNReal a x.1 * cS J.toNNReal a y.1) = fl J.toNNReal x.1 y.1 * (cS J.toNNReal a x.1 * cS J.toNNReal a y.1) + _
    have nn : fl J.toNNReal x.1 y.1 = if nbr x.1 y.1 then J else 0 := by unfold fl; rw [JJ]; exact if_congr (nbr_iff _ _).symm rfl rfl
    rw [nn]
    unfold siteK
    by_cases h : x = y
    · subst h
      have : ¬ nbr x.1 x.1 := by unfold nbr; simp
      rw [ite_eq_right this, ite_eq_left rfl, ite_eq_right this, ite_eq_left rfl, cS_mul, JJ, cf_W]
      unfold ms; field_simp; ring
    · have h' : x.1 ≠ y.1 := fun k => h (Subtype.ext k)
      rw [ite_eq_right h', ite_eq_right h, add_zero]
  have k0 : KK (Spin.ext0 e (Dom.res (siteK J a (2 - A)) V)) (fun x : V => cS J.toNNReal a x.1) = Rg.K0 (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ U) A := by
    ext x y
    unfold Rg.K0
    rw [Matrix.of_apply, ← kk]
    unfold KK Spin.ext0
    simp only [me]
    split_ifs; exacts [rfl, zero_mul _]
  have e1 : (fun x : V => 4 * l * cS J.toNNReal a x.1 ^ 4) = fun x : V => lS l J.toNNReal * ms a x.1 := by ext x; exact lS_c hJ a x.1
  rw [← (good_phi hl b).same.1, ← gibbsK_ev]
  have := Spin.ev_ext0 (nphi_law (mu := 2 * b) hl) e (Dom.res (siteK J a (2 - A)) V) fun φ => F (Phi4.ext U φ)
  refine Eq.trans this.symm ?_
  rw [GS.ev_avg hl, avg_rs _ _ _ (c := fun x : V => cS J.toNNReal a x.1) fun x => cS_pos hJ a0 x.1, e1, k0]
  rfl

/-- `∫ ρ χ` over the part, in the variables of the whole region. -/
lemma Lf_all {U V : Finset Z4} (h : U ⊆ V) (ρ : Site → ℝ) (χ : V → ℝ) : Lf J a U ρ (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) = Src.lin (fun x : V => if x.1 ∈ U then ms a x.1 * ρ x.1 else 0) χ := by
  classical
  unfold Lf Src.lin
  rw [← Finset.inter_eq_right.2 h, ← Finset.sum_ite_mem, ← Finset.sum_coe_sort V]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (x.1 ∈ V ∩ U) ↔ x.1 ∈ U := by rw [Finset.mem_inter]; exact ⟨fun k => k.2, fun k => ⟨x.2, k⟩⟩
  simp only [hx]
  split_ifs
  · rw [chi_ext hl J0 a0, vS_ms]; ring
  · ring

lemma Lf_part {U V : Finset Z4} (h : U ⊆ V) (ρ : Site → ℝ) (χ : V → ℝ) : Lf J a U ρ (Phi4.ext U fun x => cS J.toNNReal a x.1 * χ ⟨x.1, h x.2⟩) = Src.lin (fun x : V => if x.1 ∈ U then ms a x.1 * ρ x.1 else 0) χ := by
  rw [← Lf_all hl J0 a0 h]
  unfold Lf
  refine Finset.sum_congr rfl fun x hx => ?_
  unfold chiL
  rw [Phi4.ext_in _ ⟨x, hx⟩, Phi4.ext_in _ ⟨x, h hx⟩]

end one

/-- The model on the sphere has the properties of `Rg`, if the propagator divided by a constant `ζ ≤ D` has bounded sums of its power `3/2` and `ζ A ≤ 3`. -/
lemma region_absZ : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧
    ∀ {S D l b J a A v ζ : ℝ} {N : ℕ} {V : Finset Z4}, 0 ≤ S → 1 ≤ D → 0 < l → Critical (phiSpin l b) J → 0 < a → a ≤ a₀ → 0 ≤ A → 0 < ζ → ζ ≤ D → ζ * A ≤ 3 →
      (∀ (V : Finset Z4) (x : Z4), ∑ z ∈ V, ms a z * √(Gs l (2 * b) J.toNNReal a V x z / ζ) ^ 3 ≤ S) → 1 ≤ N → ∑ x ∈ V \ zb N, ms a x ≤ v → 4 * (D * RR S (I4 + 1)) * v ≤ 1 →
      Rg (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ zb N) A (D * RR S (I4 + 1)) (I4 + 1) v (2 ^ 16 / (a ^ 2 * N)) := by
  obtain ⟨r3, a3, r30, a30, a31, h3⟩ := vol_ev one_pos
  refine ⟨a3, a30, a31, fun {S D l b J a A v ζ N V} S0 D1 hl hJ a0 ha3 A0 z0 zD zA hS hN hv sm => ?_⟩
  have J0 : 0 < J := hJ.1.1
  have J0' : 0 < J.toNNReal := Real.toNNReal_pos.2 J0
  have Vs : ∀ F : Z4 → ℝ, ∑ x : V, F x.1 = ∑ x ∈ V, F x := fun F => Finset.sum_coe_sort V F
  refine ⟨fun x => ?_, fun x => (ms_pos a0 x.1).le, JS_nn _ a0.le _, JS_symm _ _ _, A0, ⟨ζ, D, S, z0, zD, D1, S0, zA, fun x => ?_, le_rfl⟩, ?_, ?_, sm, cross_sum J0' a0 hN V⟩
  · refine mul_pos ?_ (ms_pos a0 x.1)
    have : (0 : ℝ) < J.toNNReal := by exact_mod_cast J0'
    unfold lS; positivity
  · simp only [S2S hl J0' a0]
    rw [Vs fun z => ms a z * √(Gs l (2 * b) J.toNNReal a V x.1 z / ζ) ^ 3]
    exact hS V x.1
  · rw [Vs]; exact (h3 a a0 ha3 V).1
  · refine le_trans (le_of_eq ?_) hv
    rw [Vs fun x => if x ∈ zb N then 0 else ms a x, Finset.sdiff_eq_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> first | rfl | contradiction

/-- The case of the coupling `λ log² → 0`, with `ζ = 1`. -/
lemma region_abs {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) : ∃ Q a₀ : ℝ, 0 < Q ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧
    ∀ {l b J a A v : ℝ} {N : ℕ} {V : Finset Z4}, 0 < l → Critical (phiSpin l b) J → 0 < a → a ≤ a₀ → 0 ≤ A → A ≤ 3 → 1 ≤ N → ∑ x ∈ V \ zb N, ms a x ≤ v → 4 * Q * v ≤ 1 →
      Rg (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ zb N) A Q (I4 + 1) v (2 ^ 16 / (a ^ 2 * N)) := by
  obtain ⟨S, a1, S0, a10, a11, hS⟩ := pow_sum (C := C)
  obtain ⟨a3, a30, a31, h3⟩ := region_absZ
  have I0 := I4_pos
  refine ⟨1 * RR S (I4 + 1), min a1 a3, by unfold RR; positivity, lt_min a10 a30, (min_le_left _ _).trans a11, fun {l b J a A v N V} hl hJ a0 ha A0 A3 hN hv sm => ?_⟩
  have cr := (crit_eq hl hJ).2
  exact h3 S0 le_rfl hl hJ a0 (ha.trans (min_le_right _ _)) A0 one_pos le_rfl (by rwa [one_mul]) (fun V x => by
    simp only [div_one]
    exact hS hl (by rw [cr]; exact I hl _) a0 (ha.trans (min_le_left _ _)) V x) hN hv sm

/-- What is known of a light field in a cube and in any larger region.  `v` is a bound for the volume of the rest. -/
def Rgn (R l b J a A : ℝ) : Prop :=
    ∀ {T v : ℝ} {N : ℕ} {V : Finset Z4}, 1 ≤ N → zb N ⊆ V → ∑ x ∈ V \ zb N, ms a x ≤ v → R * v ≤ 1 →
      gibbsK (phiSpin l b) (siteK J a (2 - A)) (zb N) (fun φ => Lf J a (zb N) (fun _ => 1) φ ^ 2) ≤ T → R / (a ^ 2 * N) * (1 + T) ≤ 1 →
        (∀ ρ : Site → ℝ, (∀ x, |ρ x| ≤ 1) → gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Lf J a V ρ φ ^ 2) ≤ R * (1 + T)) ∧
        (∀ ρ : Site → ℝ, (∀ x, |ρ x| ≤ 1) → gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Lf J a V ρ φ ^ 2) ≤ (∑ x ∈ V, ms a x * |ρ x|) * (R * (1 + T))) ∧
        (∀ ρ : Site → ℝ, (∀ x, |ρ x| ≤ 1) → gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Lf J a (V \ zb N) ρ φ ^ 2) ≤ R * v * (1 + T)) ∧
        ∀ q : ℝ, 0 ≤ q → ∀ E : ℝ, E = Real.exp (q ^ 2 * (R / (a ^ 2 * N)) * (1 + T) ^ 2) →
          gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.exp (q * Lf J a (zb N) (fun _ => 1) φ)) ≤ E * gibbsK (phiSpin l b) (siteK J a (2 - A)) (zb N) (fun φ => Real.exp (q * Lf J a (zb N) (fun _ => 1) φ)) ∧
          ∀ ρ : Site → ℝ, (∀ x ∈ zb N, |ρ x| ≤ q) →
            |gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.cos (Lf J a (zb N) ρ φ)) - gibbsK (phiSpin l b) (siteK J a (2 - A)) (zb N) fun φ => Real.cos (Lf J a (zb N) ρ φ)|
              ≤ (E - 1) * gibbsK (phiSpin l b) (siteK J a (2 - A)) (zb N) (fun φ => Real.exp (q * Lf J a (zb N) (fun _ => 1) φ)) ∧
            |gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => Real.sin (Lf J a (zb N) ρ φ)) - gibbsK (phiSpin l b) (siteK J a (2 - A)) (zb N) fun φ => Real.sin (Lf J a (zb N) ρ φ)|
              ≤ (E - 1) * gibbsK (phiSpin l b) (siteK J a (2 - A)) (zb N) (fun φ => Real.exp (q * Lf J a (zb N) (fun _ => 1) φ))

lemma region_core {Q : ℝ} (Q0 : 0 < Q) : ∃ R : ℝ, 0 < R ∧ ∀ {l b J a A : ℝ}, 0 < l → Critical (phiSpin l b) J → 0 < a →
    (∀ {v : ℝ} {N : ℕ} {V : Finset Z4}, 1 ≤ N → ∑ x ∈ V \ zb N, ms a x ≤ v → 4 * Q * v ≤ 1 →
      Rg (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ zb N) A Q (I4 + 1) v (2 ^ 16 / (a ^ 2 * N))) →
    Rgn R l b J a A := by
  have I0 := I4_pos
  set R := 8 * 2 ^ 16 * Q ^ 2 + 4 * Q * (I4 + 2) with hR
  have R1 : 8 * 2 ^ 16 * Q ^ 2 ≤ R := le_add_of_nonneg_right (by positivity)
  have R2 : 4 * Q * (I4 + 1) ≤ R := by have : 0 ≤ 8 * 2 ^ 16 * Q ^ 2 := by positivity
                                       rw [hR]; nlinarith
  have R3 : 4 * Q ≤ R := by have : 0 ≤ 8 * 2 ^ 16 * Q ^ 2 := by positivity
                            have : 0 ≤ Q * I4 := by positivity
                            rw [hR]; nlinarith
  refine ⟨R, by positivity, fun {l b J a A} hl hJ a0 h {T v N V} hN sub hv vs hT sm => ?_⟩
  have J0 : 0 < J := hJ.1.1
  have v0 : 0 ≤ v := (Finset.sum_nonneg fun x _ => (ms_pos a0 x).le).trans hv
  have G := h (N := N) (V := V) hN hv ((mul_le_mul_of_nonneg_right R3 v0).trans vs)
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have aN : 0 < a ^ 2 * N := by positivity
  -- the averages in the cube
  have w1 : ∀ x : V, (if x.1 ∈ zb N then ms a x.1 * 1 else 0) = Rg.mP (fun x : V => ms a x.1) (fun x => x.1 ∈ zb N) x := fun x => by unfold Rg.mP; simp only [mul_one]
  have L1 : ∀ χ : V → ℝ, Lf J a (zb N) (fun _ => 1) (Phi4.ext V fun x => cS J.toNNReal a x.1 * χ x) = Src.lin (Rg.mP (fun x : V => ms a x.1) fun x => x.1 ∈ zb N) χ := fun χ => by
    rw [Lf_all hl J0 a0 sub]; exact congrArg (fun k => Src.lin k χ) (funext w1)
  have L2 : ∀ χ : V → ℝ, Lf J a (zb N) (fun _ => 1) (Phi4.ext (zb N) fun x => cS J.toNNReal a x.1 * χ ⟨x.1, sub x.2⟩) = Src.lin (Rg.mP (fun x : V => ms a x.1) fun x => x.1 ∈ zb N) χ := fun χ => by
    rw [Lf_part hl J0 a0 sub]; exact congrArg (fun k => Src.lin k χ) (funext w1)
  have sq : ∀ (q : ℝ) (χ : V → ℝ), q * Src.lin (Rg.mP (fun x : V => ms a x.1) fun x => x.1 ∈ zb N) χ = Src.lin (q • Rg.mP (fun x : V => ms a x.1) fun x => x.1 ∈ zb N) χ := fun q χ => (Src.lin_smul _ _ _).symm
  rw [to_part hl J0 a0 sub] at hT
  simp only [L2] at hT
  have T1 : 0 ≤ 1 + T := by
    have : 0 ≤ T := le_trans (avg_nonneg' G.hl _ fun χ => sq_nonneg _) hT
    linarith
  have M := G.main (T := T) hT (by
    refine le_trans ?_ sm
    refine mul_le_mul_of_nonneg_right ?_ T1
    calc _ = 8 * 2 ^ 16 * Q ^ 2 / (a ^ 2 * N) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right R1 aN.le)
  -- second moments
  have mom : ∀ (k w : V → ℝ) (W' : ℝ), (∀ x, |k x| ≤ w x) → (∀ x, w x ≤ ms a x.1) → ∑ x, w x ≤ W' →
      avg (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) (fun χ => Src.lin k χ ^ 2) ≤ W' * (Q * (4 * (1 + T))) := fun k w W' k1 w1 hW => by
    rw [sq_sum G.hl]
    set K := JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1 with hK
    have p := S2_nonneg (b := bS (2 * b) J.toNNReal a V) G.hl G.dn
    have gz : ∀ x, k x * mf (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) K k x ≤ w x * (Q * (4 * (1 + T))) := fun x => by
      have a1 : |mf (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) K k x| ≤ Q * (4 * (1 + T)) := by
        refine le_trans ?_ (M.1 x)
        unfold mf
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (p x y)]
        exact mul_le_mul_of_nonneg_left ((k1 y).trans (w1 y)) (p x y)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (k1 x) a1 (abs_nonneg _) ((abs_nonneg _).trans (k1 x))
    refine (Finset.sum_le_sum fun x _ => gz x).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hW (by positivity)
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_, fun ρ hρ => ?_, fun q q0 E hE => ?_⟩
  · rw [to_all hl J0 a0]
    simp only [Lf_all hl J0 a0 (Finset.Subset.refl V)]
    refine (mom _ (fun x => ms a x.1) (I4 + 1) (fun x => ?_) (fun x => le_rfl) G.hV).trans ?_
    · have m := ms_pos a0 x.1
      rw [ite_eq_left x.2, abs_mul, abs_of_pos m]; exact mul_le_of_le_one_right m.le (hρ _)
    · have := mul_le_mul_of_nonneg_right R2 T1; linarith
  · rw [to_all hl J0 a0]
    simp only [Lf_all hl J0 a0 (Finset.Subset.refl V)]
    refine (mom _ (fun x => ms a x.1 * |ρ x.1|) (∑ x ∈ V, ms a x * |ρ x|) (fun x => ?_) (fun x => mul_le_of_le_one_right (ms_pos a0 x.1).le (hρ _)) (Finset.sum_coe_sort V fun x => ms a x * |ρ x|).le).trans ?_
    · rw [ite_eq_left x.2, abs_mul, abs_of_pos (ms_pos a0 x.1)]
    · refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun x _ => mul_nonneg (ms_pos a0 x).le (abs_nonneg _))
      have := mul_le_mul_of_nonneg_right R3 T1; linarith
  · rw [to_all hl J0 a0]
    simp only [Lf_all hl J0 a0 (Finset.sdiff_subset : V \ zb N ⊆ V)]
    refine (mom _ (fun x => if x.1 ∈ zb N then 0 else ms a x.1) v (fun x => ?_) (fun x => ?_) G.hv).trans ?_
    · simp only [Finset.mem_sdiff, x.2, true_and]
      have m := ms_pos a0 x.1
      by_cases hx : x.1 ∈ zb N
      · simp [hx]
      · simp only [hx, not_false_eq_true, ite_true, ite_false]
        rw [abs_mul, abs_of_pos m]; exact mul_le_of_le_one_right m.le (hρ _)
    · split_ifs; exacts [(ms_pos a0 x.1).le, le_rfl]
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right R3 v0) T1; linarith
  · have eE : Real.exp (8 * q ^ 2 * (2 ^ 16 / (a ^ 2 * N)) * Q ^ 2 * (1 + T) ^ 2) ≤ E := by
      rw [hE]; refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      calc _ = q ^ 2 * (8 * 2 ^ 16 * Q ^ 2 / (a ^ 2 * N)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right R1 aN.le) (sq_nonneg q)
    obtain ⟨m1, m2⟩ := M.2 q q0
    have P0 := avg_nonneg' (b := bS (2 * b) J.toNNReal a V) G.hl (Rg.K0 (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ zb N) A) (p := fun φ => Real.exp (Src.lin (q • Rg.mP (fun x : V => ms a x.1) fun x => x.1 ∈ zb N) φ)) fun φ => (Real.exp_pos _).le
    refine ⟨?_, fun ρ hρ => ?_⟩
    · rw [to_all hl J0 a0, to_part hl J0 a0 sub]
      simp only [L1, L2, sq]
      exact m1.trans (mul_le_mul_of_nonneg_right eE P0)
    · have := m2 (fun x : V => if x.1 ∈ zb N then ms a x.1 * ρ x.1 else 0) fun x => by
        unfold Rg.mP
        dsimp only
        split_ifs with hx
        · have m := ms_pos a0 x.1
          rw [abs_mul, abs_of_pos m, mul_comm]; exact mul_le_mul_of_nonneg_right (hρ _ hx) m.le
        · simp
      have e2 := mul_le_mul_of_nonneg_right (sub_le_sub_right eE 1) P0
      simp only [to_all hl J0 a0 V, to_part hl J0 a0 sub, L2, sq, Lf_all hl J0 a0 sub, Lf_part hl J0 a0 sub]
      exact ⟨this.1.trans e2, this.2.trans e2⟩

/-- **A light field in a cube and in any larger region.** -/
theorem region {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) : ∃ R a₀ : ℝ, 0 < R ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧
    ∀ {l b J a A : ℝ}, 0 < l → Critical (phiSpin l b) J → 0 < a → a ≤ a₀ → 0 ≤ A → A ≤ 3 → Rgn R l b J a A := by
  obtain ⟨Q, a₀, Q0, a00, a01, h⟩ := region_abs I
  obtain ⟨R, R0, H⟩ := region_core Q0
  exact ⟨R, a₀, R0, a00, a01, fun hl hJ a0 ha A0 A3 => H hl hJ a0 fun hN hv sm => h hl hJ a0 ha A0 A3 hN hv sm⟩

/-- The same when the propagator has a constant `ζ`; the offset can be as large as `3/ζ`. -/
theorem regionZ {S D : ℝ} (S0 : 0 ≤ S) (D1 : 1 ≤ D) : ∃ R a₀ : ℝ, 0 < R ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧
    ∀ {l b J a A ζ : ℝ}, 0 < l → Critical (phiSpin l b) J → 0 < a → a ≤ a₀ → 0 ≤ A → 0 < ζ → ζ ≤ D → ζ * A ≤ 3 →
      (∀ (V : Finset Z4) (x : Z4), ∑ z ∈ V, ms a z * √(Gs l (2 * b) J.toNNReal a V x z / ζ) ^ 3 ≤ S) → Rgn R l b J a A := by
  obtain ⟨a₀, a00, a01, h⟩ := region_absZ
  have I0 := I4_pos
  obtain ⟨R, R0, H⟩ := region_core (Q := D * RR S (I4 + 1)) (by unfold RR; positivity)
  exact ⟨R, a₀, R0, a00, a01, fun hl hJ a0 ha A0 z0 zD zA hS => H hl hJ a0 fun hN hv sm => h S0 D1 hl hJ a0 ha A0 z0 zD zA hS hN hv sm⟩

end FlatTriviality
