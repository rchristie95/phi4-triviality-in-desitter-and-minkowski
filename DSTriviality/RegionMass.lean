module

public import DSTriviality.BridgeInfModes

/-!
# The second moment as a function of the mass, uniformly in the region

`S_V(A) = ⟨(∑_V m χ)²⟩` with the mass `2 - A`.  It increases in the region `V` and in `A`, and `1/(1 + S_V(A))` is Lipschitz in `A` with a constant that does not depend on the region (`mass_lip`).
So the limit for the infinite lattice is continuous in the mass, and it takes all values between two of its values (`exact_mass`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm)
open GS (nphi)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- The second moment in a region. -/
noncomputable def SV (l b J a : ℝ) (A : ℝ) (V : Finset Site) : ℝ := gibbsK (phiSpin l b) (siteK J a (2 - A)) V fun φ => Lf J a V (fun _ => 1) φ ^ 2

section one
variable {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a)
include hl J0 a0

lemma SV_nn (A : ℝ) (V : Finset Site) : 0 ≤ SV l b J a A V := site_sq hl J0 a0 V A _

lemma SV_lin (A : ℝ) (V : Finset Site) : SV l b J a A V = avg (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) fun χ => Src.lin (fun x : V => ms a x.1) χ ^ 2 := by
  unfold SV
  simp only [to_all hl J0 a0, Lf_lin hl J0 a0, mul_one]

lemma SV_mass {A A' : ℝ} (A0 : 0 ≤ A) (h : A ≤ A') (V : Finset Site) : SV l b J a A V ≤ SV l b J a A' V := (site_mass hl J0 a0 V A0 h fun _ => zero_le_one).1

/-- The second moment increases with the region. -/
lemma SV_sub {A : ℝ} (A0 : 0 ≤ A) {U V : Finset Site} (h : U ⊆ V) : SV l b J a A U ≤ SV l b J a A V := by
  classical
  rw [SV_lin hl J0 a0 A V]
  unfold SV
  rw [to_part hl J0 a0 h]
  simp only [Lf_part hl J0 a0 h, mul_one]
  have P := lin_sm hl J0 a0 V
  have nn := all_nn hl J0 a0 V A0
  have k0 : EntryNonneg (Rg.K0 (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ U) A) := fun x y => by
    unfold Rg.K0; rw [Matrix.of_apply]; split_ifs; exacts [nn x y, le_rfl]
  have le : ∀ x y, Rg.K0 (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ U) A x y ≤ (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) x y := fun x y => by
    unfold Rg.K0; rw [Matrix.of_apply]; split_ifs; exacts [le_rfl, nn x y]
  have g0 : ∀ x : V, 0 ≤ if x.1 ∈ U then ms a x.1 else 0 := fun x => by split_ifs; exacts [(ms_pos a0 _).le, le_rfl]
  have g1 : ∀ x : V, (if x.1 ∈ U then ms a x.1 else 0) ≤ ms a x.1 := fun x => by split_ifs; exacts [le_rfl, (ms_pos a0 _).le]
  rw [sq_sum P, sq_sum P]
  exact Finset.sum_le_sum fun x _ => mul_le_mul (g1 x) (mf_mono P k0 le g0 g1 x) (mf_nn P k0 g0 x) (ms_pos a0 _).le

end one

/-- **The dependence on the mass**, uniformly in the region. -/
theorem mass_lip_core {Q l b J a A₂ : ℝ} (hl : 0 < l) (hJ : Critical (phiSpin l b) J) (a0 : 0 < a)
    (h : ∀ {A : ℝ} {v : ℝ} {N : ℕ} {V : Finset Z4}, 0 ≤ A → A ≤ A₂ → 1 ≤ N → ∑ x ∈ V \ zb N, ms a x ≤ v → 4 * Q * v ≤ 1 →
      Rg (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ zb N) A Q (I4 + 1) v (2 ^ 16 / (a ^ 2 * N)))
    {A A' : ℝ} (V : Finset Site) (A0 : 0 ≤ A) (hA : A ≤ A') (A3 : A' ≤ A₂) :
    1 / (1 + SV l b J a A V) - (I4 + 1) * Q ^ 2 * (A' - A) ≤ 1 / (1 + SV l b J a A' V) := by
  have I0 := I4_pos
  have J0 : 0 < J := hJ.1.1
  have P := lin_sm hl J0 a0 V
  have m0 : ∀ x : V, 0 ≤ ms a x.1 := fun x => (ms_pos a0 x.1).le
  -- the whole region as a part of itself
  set N := V.sup nrm + 1 with hN
  have sub : V ⊆ zb N := fun x hx => mem_zb.2 ((Finset.le_sup hx).trans (Nat.le_succ _))
  have G : ∀ s : ℝ, 0 ≤ s → s ≤ A₂ → _ := fun s s0 s3 => h (N := N) (V := V) (v := 0) s0 s3 (Nat.le_add_left 1 _) (by rw [Finset.sdiff_eq_empty_iff_subset.2 sub, Finset.sum_empty]) (by rw [mul_zero]; exact zero_le_one)
  rw [SV_lin hl J0 a0, SV_lin hl J0 a0]
  set lam : V → ℝ := fun x => lS l J.toNNReal * ms a x.1 with hlam
  set B : Matrix V V ℝ := Matrix.diagonal fun x : V => (A' - A) * ms a x.1 with hB
  have line : ∀ s : ℝ, (JS J.toNNReal a V + Matrix.diagonal fun x : V => A * ms a x.1) + s • B = JS J.toNNReal a V + Matrix.diagonal fun x : V => (A + s * (A' - A)) * ms a x.1 := fun s => by
    ext x y
    simp only [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have B0 : EntryNonneg B := fun x y => by
    rw [hB, Matrix.diagonal_apply]; split_ifs; exacts [mul_nonneg (by linarith) (m0 x), le_rfl]
  have g := sq_grow (b := bS (2 * b) J.toNNReal a V) P (all_nn hl J0 a0 V A0) B0 (h := fun x : V => ms a x.1) m0 (δ := (I4 + 1) * Q ^ 2 * (A' - A)) fun s s0 s1 => by
    rw [line]
    have t0 : 0 ≤ A + s * (A' - A) := add_nonneg A0 (mul_nonneg s0 (by linarith))
    have t3 : A + s * (A' - A) ≤ A₂ := by nlinarith
    have H := G _ t0 t3
    set K := JS J.toNNReal a V + Matrix.diagonal fun x : V => (A + s * (A' - A)) * ms a x.1 with hK
    have mb : ∀ z, mf lam (bS (2 * b) J.toNNReal a V) K (fun x : V => ms a x.1) z ≤ Q * (1 + avg lam (bS (2 * b) J.toNNReal a V) K fun φ => Src.lin (fun x : V => ms a x.1) φ ^ 2) := fun z => by
      have := H.mf_le zero_le_one le_rfl z
      rwa [Rg.Ms_one] at this
    set M := Q * (1 + avg lam (bS (2 * b) J.toNNReal a V) K fun φ => Src.lin (fun x : V => ms a x.1) φ ^ 2) with hM
    have mn := mf_nn (b := bS (2 * b) J.toNNReal a V) P (all_nn hl J0 a0 V t0) m0
    have e : PhiFour.BB lam (bS (2 * b) J.toNNReal a V) K B (fun x : V => ms a x.1) = ∑ z, (A' - A) * ms a z.1 * mf lam (bS (2 * b) J.toNNReal a V) K (fun x : V => ms a x.1) z ^ 2 := by
      unfold PhiFour.BB
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z (fun j _ hj => by rw [hB, Matrix.diagonal_apply_ne' _ hj, zero_mul]) (by simp), hB, Matrix.diagonal_apply_eq]; ring
    rw [e]
    calc _ ≤ ∑ z : V, (A' - A) * ms a z.1 * M ^ 2 := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mn z) (mb z) 2) (mul_nonneg (by linarith) (m0 z))
      _ = (∑ z : V, ms a z.1) * ((A' - A) * M ^ 2) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ (I4 + 1) * ((A' - A) * M ^ 2) := mul_le_mul_of_nonneg_right H.hV (mul_nonneg (by linarith) (sq_nonneg _))
      _ = _ := by rw [hM]; ring
  have := line 1
  rw [one_smul, one_mul, add_sub_cancel] at this
  rwa [this] at g

theorem mass_lip {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) : ∃ R a₀ : ℝ, 0 ≤ R ∧ 0 < a₀ ∧ ∀ {l b J a A A' : ℝ} (V : Finset Site), 0 < l → Critical (phiSpin l b) J → 0 < a → a ≤ a₀ → 0 ≤ A → A ≤ A' → A' ≤ 3 →
    1 / (1 + SV l b J a A V) - R * (A' - A) ≤ 1 / (1 + SV l b J a A' V) := by
  obtain ⟨Q, a₀, Q0, a00, -, h⟩ := region_abs I
  have I0 := I4_pos
  exact ⟨(I4 + 1) * Q ^ 2, a₀, by positivity, a00, fun V hl hJ a0 ha A0 hA A3 => mass_lip_core hl hJ a0 (fun A0 A3 hN hv sm => h hl hJ a0 ha A0 A3 hN hv sm) V A0 hA A3⟩

/-- The same when the propagator has a constant `ζ`; the offset can be as large as `3/ζ`. -/
theorem mass_lipZ {S D : ℝ} (S0 : 0 ≤ S) (D1 : 1 ≤ D) : ∃ R a₀ : ℝ, 0 ≤ R ∧ 0 < a₀ ∧ ∀ {l b J a A A' ζ : ℝ} (V : Finset Site), 0 < l → Critical (phiSpin l b) J → 0 < a → a ≤ a₀ → 0 < ζ → ζ ≤ D →
    (∀ (V : Finset Z4) (x : Z4), ∑ z ∈ V, ms a z * √(Gs l (2 * b) J.toNNReal a V x z / ζ) ^ 3 ≤ S) → 0 ≤ A → A ≤ A' → A' ≤ 3 / ζ →
    1 / (1 + SV l b J a A V) - R * (A' - A) ≤ 1 / (1 + SV l b J a A' V) := by
  obtain ⟨a₀, a00, a01, h⟩ := region_absZ
  have I0 := I4_pos
  exact ⟨(I4 + 1) * (D * RR S (I4 + 1)) ^ 2, a₀, by positivity, a00, fun V hl hJ a0 ha z0 zD hS A0 hA A3 =>
    mass_lip_core hl hJ a0 (fun A0 A3 hN hv sm => h S0 D1 hl hJ a0 ha A0 z0 zD (by rwa [le_div_iff₀' z0] at A3) hS hN hv sm) V A0 hA A3⟩

/-- **All values are taken** by the second moment of the infinite lattice. -/
theorem exact_mass {l b J a R A1 A2 A₂ X : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (R0 : 0 ≤ R)
    (lip : ∀ {A A' : ℝ} (V : Finset Site), 0 ≤ A → A ≤ A' → A' ≤ A₂ → 1 / (1 + SV l b J a A V) - R * (A' - A) ≤ 1 / (1 + SV l b J a A' V))
    (h0 : 0 ≤ A1) (h12 : A1 ≤ A2) (h3 : A2 ≤ A₂) (X0 : 0 ≤ X) (h1 : ∀ V, SV l b J a A1 V ≤ X) (h2 : ∃ V, X ≤ SV l b J a A2 V) :
    ∃ A, A1 ≤ A ∧ A ≤ A2 ∧ Tendsto (SV l b J a A) atTop (𝓝 X) := by
  have nn := fun A V => SV_nn (b := b) hl J0 a0 A V
  set g : ℝ → Finset Site → ℝ := fun A V => 1 / (1 + SV l b J a A V) with hg
  have g0 : ∀ A V, 0 < g A V := fun A V => by have := nn A V; simp only [hg]; positivity
  have bdd : ∀ A, BddBelow (Set.range (g A)) := fun A => ⟨0, by rintro _ ⟨V, rfl⟩; exact (g0 A V).le⟩
  set G : ℝ → ℝ := fun A => ⨅ V, g A V with hG
  have anti : ∀ A, 0 ≤ A → Antitone (g A) := fun A A0 U V h => one_div_le_one_div_of_le (by have := nn A U; linarith) (add_le_add le_rfl (SV_sub hl J0 a0 A0 h))
  have lim : ∀ A, 0 ≤ A → Tendsto (g A) atTop (𝓝 (G A)) := fun A A0 => tendsto_atTop_ciInf (anti A A0) (bdd A)
  have d1 : ∀ {A A'}, 0 ≤ A → A ≤ A' → G A' ≤ G A := fun {A A'} A0 h => ciInf_mono (bdd A') fun V => one_div_le_one_div_of_le (by have := nn A V; linarith) (add_le_add le_rfl (SV_mass hl J0 a0 A0 h V))
  have d2 : ∀ {A A'}, 0 ≤ A → A ≤ A' → A' ≤ A₂ → G A - R * (A' - A) ≤ G A' := fun {A A'} A0 h h3 => le_ciInf fun V => by
    have := ciInf_le (bdd A) V; have := lip V A0 h h3
    simp only [hG, hg] at *; linarith
  have cont : ContinuousOn G (Set.Icc A1 A2) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := R.toNNReal) fun x hx y hy => ?_).continuousOn
    rw [Real.coe_toNNReal _ R0, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · have k1 := d1 (h0.trans hx.1) h; have k2 := d2 (h0.trans hx.1) h (hy.2.trans h3)
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have k1 := d1 (h0.trans hy.1) h; have k2 := d2 (h0.trans hy.1) h (hx.2.trans h3)
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
  have y1 : 1 / (1 + X) ≤ G A1 := le_ciInf fun V => one_div_le_one_div_of_le (by have := nn A1 V; linarith) (add_le_add le_rfl (h1 V))
  have y2 : G A2 ≤ 1 / (1 + X) := by
    obtain ⟨V, hV⟩ := h2
    exact (ciInf_le (bdd A2) V).trans (one_div_le_one_div_of_le (by linarith) (add_le_add le_rfl hV))
  obtain ⟨A, hA, e⟩ := intermediate_value_Icc' h12 cont ⟨y2, y1⟩
  refine ⟨A, hA.1, hA.2, ?_⟩
  have L := ((lim A (h0.trans hA.1)).inv₀ (by rw [e]; positivity)).sub_const 1
  rw [e] at L
  have e2 : (1 / (1 + X))⁻¹ - 1 = X := by rw [one_div, inv_inv]; ring
  rw [e2] at L
  exact L.congr fun V => by simp only [hg]; rw [one_div, inv_inv]; ring

end FlatTriviality
