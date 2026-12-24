module

public import DSTriviality.BridgeExact
public import DSTriviality.BridgeLow

/-!
# The lowest modes of a cube and of a larger region

`cross_le`, `cross_site`: the two-point functions of a cube and of a larger region differ, in `L¹`, by at most a constant times the sum of the couplings across the boundary of the cube.
`gap_seq`: the spectral gap in the cube.
`close_core`: so the lowest modes of the cube and of the larger region are close in `L¹`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Propagator
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos W_two W_cont)
open DSTriviality.Light1 (Low Mode ap L1)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace DSTriviality.PhiFour
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The two-point functions in a region and in a part `P`. -/
lemma cross_le {lam b m : ι → ℝ} {J : Matrix ι ι ℝ} (hl : ∀ i, 0 < lam i) (hJ : EntryNonneg J) (sJ : J.IsSymm) (P : ι → Prop) [DecidablePred P] (m0 : ∀ x, 0 ≤ m x) {C β : ℝ} (C0 : 0 ≤ C)
    (hC : ∀ x, ∑ z, m z * S2 lam b J x z ≤ C) (hβ : ∑ z, ∑ z', (if P z ↔ P z' then 0 else J z z') ≤ β) :
    ∑ x, ∑ y, (if P x ∧ P y then m x * (m y * (S2 lam b J x y - S2 lam b (Rg.K0 m J P 0) x y)) else 0) ≤ C ^ 2 * β := by
  set K := Rg.K0 m J P 0 with hK
  have Ke : ∀ x y, K x y = if P x ∧ P y then J x y else 0 := fun x y => by
    rw [hK]; unfold Rg.K0; rw [Matrix.of_apply]; simp
  have K0 : EntryNonneg K := fun x y => by rw [Ke]; split_ifs; exacts [hJ x y, le_rfl]
  have KJ : ∀ x y, K x y ≤ J x y := fun x y => by rw [Ke]; split_ifs; exacts [le_rfl, hJ x y]
  have sK : K.IsSymm := by
    ext x y; rw [Matrix.transpose_apply, Ke, Ke, sJ.apply x y]; simp only [and_comm]
  have v0 : EntryNonneg (J - K) := fun x y => by rw [Matrix.sub_apply]; exact sub_nonneg.2 (KJ x y)
  have p := S2_nonneg (b := b) hl hJ
  have pK := S2_nonneg (b := b) hl K0
  set B : Matrix ι ι ℝ := Matrix.of fun z z' => if P z ↔ P z' then 0 else J z z' with hB
  have B0 : EntryNonneg B := fun z z' => by rw [hB, Matrix.of_apply]; split_ifs; exacts [le_rfl, hJ z z']
  have one : ∀ x y, P x → S2 lam b J x y - S2 lam b K x y ≤ ∑ z, ∑ z', B z z' * (S2 lam b J z x * S2 lam b J z' y) := fun x y hx => by
    have h := walk_SL hl K0 sK v0 (sJ.sub sK) b x y
    rw [add_sub_cancel] at h
    refine (sub_le_iff_le_add'.2 h).trans (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => ?_)
    by_cases hz : P z
    · have e : (J - K) z z' = B z z' := by
        rw [Matrix.sub_apply, Ke, hB, Matrix.of_apply]
        by_cases hz' : P z' <;> simp [hz, hz']
      rw [e, S2_symm (lam := lam) (b := b) (J := J) z x]
      have := mul_le_mul_of_nonneg_right (S2_mono (b := b) hl K0 KJ x z) (mul_nonneg (B0 z z') (p z' y))
      linarith
    · rw [S2_dec P (fun x y _ hy => ⟨by rw [Ke]; simp [hy], by rw [Ke]; simp [hy]⟩) hx hz, zero_mul, zero_mul]
      exact mul_nonneg (B0 _ _) (mul_nonneg (p _ _) (p _ _))
  have m1 : ∀ z, mf lam b J m z ≤ C := fun z => le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => mul_comm _ _)) (hC z)
  have mn := mf_nn (b := b) hl hJ m0
  calc _ ≤ ∑ x, ∑ y, m x * (m y * ∑ z, ∑ z', B z z' * (S2 lam b J z x * S2 lam b J z' y)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one x y h.1) (m0 y)) (m0 x)
        · exact mul_nonneg (m0 x) (mul_nonneg (m0 y) (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ => mul_nonneg (B0 _ _) (mul_nonneg (p _ _) (p _ _))))
    _ = PhiFour.BB lam b J B m := by
        unfold PhiFour.BB mf
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ z, ∑ z', B z z' * (C * C) := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (mul_le_mul (m1 z) (m1 z') (mn z') C0) (B0 _ _)
    _ = C ^ 2 * ∑ z, ∑ z', B z z' := by simp only [← Finset.sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hβ (sq_nonneg C)

end DSTriviality.PhiFour

namespace FlatTriviality

/-- What is used of the critical two-point functions `lowK`. -/
structure LkF (l b J a C : ℝ) : Prop where
  C0 : 0 ≤ C
  nn : ∀ V : Finset Site, ∀ x ∈ V, ∀ y ∈ V, 0 ≤ lowK l b J a V x y
  symm : ∀ (V : Finset Site) (x y : Site), lowK l b J a V x y = lowK l b J a V y x
  mono : ∀ U V : Finset Site, U ⊆ V → ∀ x ∈ U, ∀ y ∈ U, lowK l b J a U x y ≤ lowK l b J a V x y
  row : ∀ V : Finset Site, ∀ x ∈ V, ∑ z ∈ V, vS a z * lowK l b J a V x z ≤ C
  cross : ∀ N : ℕ, 1 ≤ N → ∀ V : Finset Site, cube N ⊆ V → ∑ x ∈ cube N, ∑ y ∈ cube N, vS a x * (vS a y * (lowK l b J a V x y - lowK l b J a (cube N) x y)) ≤ C * (1 / (a ^ 2 * N))

lemma lk_facts : ∃ C a₀ : ℝ, 0 < a₀ ∧ ∀ {l b J a : ℝ}, 0 < l → Critical (phiSpin l b) J → 0 < a → a ≤ a₀ → LkF l b J a C := by
  have I0 := I4_pos
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨S, a1, S0, a10, a11, hS⟩ := pow_sum (C := C)
  obtain ⟨r3, a3, r30, a30, a31, h3⟩ := vol_ev one_pos
  set R := I4 + 1 + S with hR
  have R0 : 0 < R := by positivity
  refine ⟨R + R ^ 2 * 2 ^ 16, min a1 a3, lt_min a10 a30, fun {l b J a} hl hJ a0 ha => ?_⟩
  have J0 : 0 < J := hJ.1.1
  have J0' : 0 < J.toNNReal := Real.toNNReal_pos.2 J0
  have cr := (crit_eq hl hJ).2
  have P := fun V : Finset Site => lin_sm hl J0 a0 V
  have nJ := fun V : Finset Site => JS_nn J.toNNReal a0.le V
  have g : ∀ V : Finset Site, ∀ x ∈ V, ∀ y ∈ V, lowK l b J a V x y = Gs l (2 * b) J.toNNReal a V x y := fun V x hx y hy => by
    rw [low_Gs hl J0 a0 V ⟨x, hx⟩ ⟨y, hy⟩]; exact S2S hl J0' a0 V _ _
  have part : ∀ U V : Finset Site, ∀ h : U ⊆ V, ∀ x y : V, x.1 ∈ U → y.1 ∈ U → lowK l b J a U x.1 y.1 = S2 (fun x : V => lS l J.toNNReal * ms a x.1) (bS (2 * b) J.toNNReal a V) (Rg.K0 (fun x : V => ms a x.1) (JS J.toNNReal a V) (fun x => x.1 ∈ U) 0) x y := fun U V h x y hx hy => by
    have k := to_part (b := b) hl J0 a0 h 0 fun φ => chiL J a φ x.1 * chiL J a φ y.1
    rw [sub_zero] at k
    unfold lowK
    rw [k]
    have c : ∀ (z : V) (hz : z.1 ∈ U) (χ : V → ℝ), chiL J a (Phi4.ext U fun x => cS J.toNNReal a x.1 * χ ⟨x.1, h x.2⟩) z.1 = χ z := fun z hz χ => by
      have := chi_ext (l := l) hl J0 a0 V χ z
      rw [← this]; unfold chiL
      rw [Phi4.ext_in _ ⟨z.1, hz⟩, Phi4.ext_in _ z]
    simp only [c x hx, c y hy]
    rfl
  have rowG : ∀ V : Finset Site, ∀ x ∈ V, ∑ z ∈ V, vS a z * lowK l b J a V x z ≤ R := fun V x hx => by
    have h1 := hS hl (by rw [cr]; exact I hl (2 * b) : IR l (2 * b) J.toNNReal C) a0 (ha.trans (min_le_left _ _)) V x
    have h2 := (h3 a a0 (ha.trans (min_le_right _ _)) V).1
    refine le_trans ?_ (add_le_add h2 h1)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [vS_ms, g V x hx z hz]
    set G := Gs l (2 * b) J.toNNReal a V x z with hG
    have G0 : 0 ≤ G := Gs_nn hl a V x z
    have q0 := Real.sqrt_nonneg G
    have e : G = √G ^ 2 := (Real.sq_sqrt G0).symm
    have : G ≤ 1 + √G ^ 3 := by
      rcases le_total (√G) 1 with h | h
      · have := pow_le_one₀ q0 h (n := 2); have := pow_nonneg q0 3; linarith
      · have := pow_le_pow_right₀ h (by norm_num : 2 ≤ 3); linarith
    have := mul_le_mul_of_nonneg_left this (ms_pos a0 z).le
    linarith
  refine ⟨by positivity, fun V x hx y hy => ?_, fun V x y => ?_, fun U V h x hx y hy => ?_, fun V x hx => (rowG V x hx).trans (le_add_of_nonneg_right (by positivity)), fun N hN V sub => ?_⟩
  · rw [g V x hx y hy]; exact Gs_nn hl a V x y
  · unfold lowK; simp only [mul_comm]
  · rw [part U V h ⟨x, h hx⟩ ⟨y, h hy⟩ hx hy, low_Gs hl J0 a0 V ⟨x, h hx⟩ ⟨y, h hy⟩]
    refine S2_mono (P V) (fun x y => ?_) (fun x y => ?_) _ _
    · unfold Rg.K0; rw [Matrix.of_apply]; simp only [zero_mul, Matrix.diagonal_zero, add_zero]; split_ifs; exacts [nJ V x y, le_rfl]
    · unfold Rg.K0; rw [Matrix.of_apply]; simp only [zero_mul, Matrix.diagonal_zero, add_zero]; split_ifs; exacts [le_rfl, nJ V x y]
  · have N0 : (0:ℝ) < N := by exact_mod_cast hN
    have h := cross_le (b := bS (2 * b) J.toNNReal a V) (m := fun x : V => ms a x.1) (P V) (nJ V) (JS_symm _ _ _) (fun x : V => x.1 ∈ cube N) (fun x => (ms_pos a0 x.1).le) (C := R) R0.le (fun x => by
      have := rowG V x.1 x.2
      rw [← Finset.sum_coe_sort V] at this
      simp only [vS_ms, low_Gs hl J0 a0 V x] at this; exact this) (cross_sum J0' a0 hN V)
    have F : ∀ f : Site → Site → ℝ, ∑ x ∈ cube N, ∑ y ∈ cube N, f x y = ∑ x : V, ∑ y : V, if x.1 ∈ cube N ∧ y.1 ∈ cube N then f x.1 y.1 else 0 := fun f => by
      have e1 : ∀ g : Site → ℝ, ∑ x ∈ cube N, g x = ∑ x : V, if x.1 ∈ cube N then g x.1 else 0 := fun g => by
        rw [Finset.sum_coe_sort V fun x => if x ∈ cube N then g x else 0, Finset.sum_ite_mem, Finset.inter_eq_right.2 sub]
      rw [e1]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rw [e1]; exact Finset.sum_congr rfl fun y _ => by simp [hx]
      · simp [hx]
    rw [F]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)) (h.trans ?_)
    · split_ifs with hh
      · rw [vS_ms, vS_ms, low_Gs hl J0 a0 V x y, part (cube N) V sub x y hh.1 hh.2]
      · rfl
    · rw [← mul_div_assoc, mul_one_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left R0.le) (by positivity)

/-- A lowest mode exists in each region. -/
lemma isLow_ex {l b J a C : ℝ} (a0 : 0 < a) (H : LkF l b J a C) {V : Finset Site} (ne : V.Nonempty) : ∃ (u : Site → ℝ) (τ : ℝ), IsLow l b J a V u τ ∧ ∀ x ∉ V, u x = 0 := by
  have : Nonempty V := ne.to_subtype
  obtain ⟨u, θ, u0, nu, ev, mx⟩ := Light1.low_ex (m := fun x : V => vS a x.1) (fun x => by rw [vS_ms]; exact ms_pos a0 _) (G := fun x y : V => lowK l b J a V x.1 y.1) (fun x y => H.nn V _ x.2 _ y.2) fun x y => H.symm V _ _
  refine ⟨Phi4.ext V u, θ, ⟨fun x hx => ?_, ?_, fun x hx => ?_, fun f => ?_⟩, fun x hx => ?_⟩
  · rw [Phi4.ext_in _ ⟨x, hx⟩]; exact u0 _
  · unfold volL
    rw [← Finset.sum_coe_sort V, ← Finset.sum_coe_sort V]
    simp only [Phi4.ext_in]; exact nu
  · rw [← Finset.sum_coe_sort V, Phi4.ext_in _ ⟨x, hx⟩]
    simp only [Phi4.ext_in]; exact ev ⟨x, hx⟩
  · have := mx fun x => f x.1
    rw [← Finset.sum_coe_sort V, ← Finset.sum_coe_sort V fun x => vS a x * f x ^ 2]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) this
    rw [← Finset.sum_coe_sort V]; rfl
  · unfold Phi4.ext; simp [hx]

/-- The estimates for the lowest mode along a sequence. -/
theorem lowest_seq {l b J a : ℕ → ℝ} {N : ℕ → ℕ} {Λ : ℕ → Finset Site} (s : SeqLight l b J a N Λ) {u : ℕ → Site → ℝ} {τ : ℕ → ℝ} (hlow : ∀ᶠ n in atTop, IsLow (l n) (b n) (J n) (a n) (Λ n) (u n) (τ n)) :
    ∃ (B κ₁ : ℝ) (e : ℕ → ℝ), Tendsto (fun n => 2 * e n) atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∃ (ρ : Λ n → ℝ) (A : Finset (Λ n)),
      Low (fun x : Λ n => ms (a n) x.1) (S2 (fun x : Λ n => lS (l n) (J n).toNNReal * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n))) ρ A (2 * e n) B κ₁ (1 / 1024) (I4 / 2) (I4 + 1) ∧
      Mode (fun x : Λ n => ms (a n) x.1) (S2 (fun x : Λ n => lS (l n) (J n).toNNReal * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n))) A (2 * e n) B κ₁ (1 / 1024) (I4 / 2) (I4 + 1) (fun x => u n x.1) (τ n) := by
  have I0 := I4_pos
  obtain ⟨C, I⟩ := ir_unif
  obtain ⟨B, κ₁, e₀, e00, hok⟩ := low_ev I
  have c1 : ∀ n, J n = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).1
  have c2 : ∀ n, (J n).toNNReal = Jc (nphi (l n) (2 * b n)) := fun n => (crit_eq (s.quartic n) (s.crit n)).2
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have J0' : ∀ n, 0 < (J n).toNNReal := fun n => Real.toNNReal_pos.2 (J0 n)
  have JJ : ∀ n, (((J n).toNNReal : ℝ≥0) : ℝ) = J n := fun n => Real.coe_toNNReal _ (J0 n).le
  set X : ℕ → ℝ := fun n => 1 + Real.log (1 + 2 * N n) with hX
  set Z : ℕ → ℝ := fun n => 1 + Real.log (1 + N n) with hZ
  have Z1 : ∀ n, 1 ≤ Z n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have X1 : ∀ n, 1 ≤ X n := fun n => le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have XZ : ∀ n, X n ≤ 2 * Z n := fun n => by
    have N0 : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
    have h : Real.log (1 + 2 * N n) ≤ Real.log ((1 + N n) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h
    simp only [hX, hZ]; push_cast at h; linarith
  set uu : ℕ → ℝ := fun n => l n / J n ^ 2 * X n ^ 2 with hu
  have q0 : ∀ n, 0 < l n / J n ^ 2 := fun n => div_pos (s.quartic n) (pow_pos (J0 n) 2)
  have ut : Tendsto uu atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (q0 n).le (sq_nonneg _)) (fun n => ?_) (by simpa using s.small.const_mul 4)
    calc uu n ≤ l n / J n ^ 2 * (2 * Z n) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [X1 n]) (XZ n) 2) (q0 n).le
      _ = _ := by simp only [hZ]; ring
  have grow : ∀ r : ℝ, ∀ᶠ n in atTop, ∀ x : Z4, a n * nrm x ≤ r → x ∈ Λ n := fun r => (s.grow r).mono fun n h x hx => h x fun i => by
    rw [abs_mul, abs_of_pos (s.pos n)]
    have : |(x i : ℝ)| ≤ nrm x := by
      have h : ((x i).natAbs : ℝ) ≤ nrm x := by exact_mod_cast le_nrm x i
      rwa [Nat.cast_natAbs, Int.cast_abs] at h
    exact (mul_le_mul_of_nonneg_left this (s.pos n).le).trans hx
  set lam : ℕ → ℝ := fun n => lS (l n) (J n).toNNReal with hlam
  have lamE : ∀ n, lam n = 4 * (l n / J n ^ 2) := fun n => by simp only [hlam]; unfold lS; rw [JJ, mul_div_assoc]
  have lamL' : ∀ n, lamL (l n) (J n) = lam n := fun n => by rw [lamE]; unfold lamL; rw [mul_div_assoc]
  have lam00 : ∀ n, 0 < lam n := fun n => by rw [lamE]; exact mul_pos (by norm_num) (q0 n)
  have lam0 : Tendsto lam atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (lam00 n).le) (fun n => ?_) (by simpa using ut.const_mul 4)
    rw [lamE]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (q0 n).le (one_le_pow₀ (X1 n))) (by norm_num)
  set XX : ℕ → ℝ := fun n => 2 ^ 25 * C ^ 2 * X n with hXX
  have XX0 : ∀ n, 0 ≤ XX n := fun n => mul_nonneg (by positivity) (zero_le_one.trans (X1 n))
  have lX : Tendsto (fun n => √(lam n) * XX n) atTop (𝓝 0) := by
    have h : Tendsto (fun n => lam n * XX n ^ 2) atTop (𝓝 0) := by
      have := ut.const_mul (4 * (2 ^ 25 * C ^ 2) ^ 2)
      rw [mul_zero] at this
      exact this.congr fun n => by rw [lamE]; simp only [hu, hXX]; ring
    refine (Light1.sq0 h).congr fun n => ?_
    rw [Real.sqrt_mul (lam00 n).le, Real.sqrt_sq (XX0 n)]
  -- the errors
  obtain ⟨e, et, ev⟩ := diagE (P := fun n η => lam n ≤ 1 ∧ ∃ (ρ : Λ n → ℝ) (A : Finset (Λ n)), Low (fun x : Λ n => ms (a n) x.1) (S2 (fun x : Λ n => lam n * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n))) ρ A (2 * η) B κ₁ (1 / 1024) (I4 / 2) (I4 + 1)) e00 fun η η0 hη => by
    obtain ⟨K, κ0, a₀, κ00, a₀0, H⟩ := hok η η0 hη
    filter_upwards [grow K, ut.eventually_le_const κ00, s.lim.eventually_le_const a₀0] with n g1 g2 g3
    have h := H (mu := 2 * b n) (N := N n) (s.quartic n) (s.pos n) g3 (by rw [← c1]; exact g2) (s.inside n) g1
    rw [← c2] at h
    have e1 : S2 (fun x : Λ n => lam n * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n)) = fun x y => Gs (l n) (2 * b n) (J n).toNNReal (a n) (Λ n) x.1 y.1 := by
      ext x y; exact S2S (s.quartic n) (J0' n) (s.pos n) (Λ n) x y
    rw [e1]; exact h
  have e2t : Tendsto (fun n => 2 * e n) atTop (𝓝 0) := by simpa using et.const_mul 2
  have ev1 : ∀ᶠ n in atTop, a n ≤ 1 ∧ 1 ≤ N n := by
    filter_upwards [s.lim.eventually_le_const one_pos, grow 1] with n h1 h3
    refine ⟨h1, ?_⟩
    set v : Z4 := fun _ => 1 with hv
    have nv : nrm v = 1 := le_antisymm (Current.nrm_le.2 fun i => by simp [hv]) (by have := le_nrm v 0; simpa [hv] using this)
    have := mem_zb.1 (s.inside n (h3 v (by rw [nv]; simpa using h1)))
    omega
  -- the bounds for the mode
  have mk : ∀ᶠ n in atTop, ∃ (ρ : Λ n → ℝ) (A : Finset (Λ n)), Low (fun x : Λ n => ms (a n) x.1) (S2 (fun x : Λ n => lam n * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n))) ρ A (2 * e n) B κ₁ (1 / 1024) (I4 / 2) (I4 + 1) ∧ Mode (fun x : Λ n => ms (a n) x.1) (S2 (fun x : Λ n => lam n * ms (a n) x.1) (bS (2 * b n) (J n).toNNReal (a n) (Λ n)) (JS (J n).toNNReal (a n) (Λ n))) A (2 * e n) B κ₁ (1 / 1024) (I4 / 2) (I4 + 1) (fun x => u n x.1) (τ n) := by
    have t2 : Tendsto (fun n => (Light1.Eu B κ₁ (I4 / 2) (I4 + 1) + Light1.Cu B (I4 + 1) * (I4 + 1)) * (2 * e n)) atTop (𝓝 0) := by simpa using e2t.const_mul (Light1.Eu B κ₁ (I4 / 2) (I4 + 1) + Light1.Cu B (I4 + 1) * (I4 + 1))
    filter_upwards [ev, e2t.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), t2.eventually_le_const (by positivity : 0 < I4 / 2 / 2), hlow] with n ⟨h0, ρ, A, L⟩ h2 h3 H
    have K : ∀ x y : Λ n, lowK (l n) (b n) (J n) (a n) (Λ n) x.1 y.1 = _ := fun x y => low_Gs (s.quartic n) (J0 n) (s.pos n) (Λ n) x y
    refine ⟨ρ, A, L, L.mode_of h2 h3 (fun x => H.nonneg x.1 x.2) ?_ (fun x => ?_) (fun f => ?_)⟩
    · have := H.norm
      rw [volL_ms, ← Finset.sum_coe_sort (Λ n)] at this
      simp only [vS_ms] at this; exact this
    · have := H.eigen x.1 x.2
      rw [← Finset.sum_coe_sort (Λ n)] at this
      simp only [vS_ms, K x] at this; exact this
    · have := H.largest (Phi4.ext (Λ n) f)
      rw [← Finset.sum_coe_sort (Λ n), ← Finset.sum_coe_sort (Λ n) fun x => vS (a n) x * Phi4.ext (Λ n) f x ^ 2] at this
      simp only [Phi4.ext_in, vS_ms] at this
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort (Λ n)]
      simp only [Phi4.ext_in, K x]; rfl
  exact ⟨B, κ₁, e, e2t, mk⟩

/-- **The spectral gap**, in `L¹`. -/
theorem gap_seq {l b J a : ℕ → ℝ} {N : ℕ → ℕ} {Λ : ℕ → Finset Site} (s : SeqLight l b J a N Λ) {u : ℕ → Site → ℝ} {τ : ℕ → ℝ} (hlow : ∀ᶠ n in atTop, IsLow (l n) (b n) (J n) (a n) (Λ n) (u n) (τ n)) (τt : Tendsto τ atTop (𝓝 (1 / 2))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ f : Site → ℝ, ∑ x ∈ Λ n, vS (a n) x * (u n x * f x) = 0 →
      ∑ x ∈ Λ n, vS (a n) x * |f x| ≤ K * ∑ x ∈ Λ n, vS (a n) x * |f x - 1 / τ n * ∑ z ∈ Λ n, vS (a n) z * (lowK (l n) (b n) (J n) (a n) (Λ n) x z * f z)| := by
  obtain ⟨B, κ₁, e, et, ev⟩ := lowest_seq s hlow
  have it : Tendsto (fun n => 1 / τ n) atTop (𝓝 2) := by
    have := τt.inv₀ (by norm_num)
    simpa using this
  have c : Tendsto (fun n => κ₁ * |1 / τ n - 2| + 27 * B * (κ₁ * (2 * e n * (I4 + 1)) + Light1.Eu B κ₁ (I4 / 2) (I4 + 1) * (2 * e n))) atTop (𝓝 0) := by
    have h1 := ((it.sub_const 2).abs).const_mul κ₁
    have h2 := (((et.mul_const (I4 + 1)).const_mul κ₁).add (et.const_mul (Light1.Eu B κ₁ (I4 / 2) (I4 + 1)))).const_mul (27 * B)
    simpa using h1.add h2
  refine ⟨|Light1.CI B κ₁ (I4 + 1)|, abs_nonneg _, ?_⟩
  filter_upwards [ev, et.eventually_le_const one_pos, c.eventually_le_const (by norm_num : (0:ℝ) < 1 / 2), it.eventually_const_le (by norm_num : (0:ℝ) < 2), it.eventually_le_const (by norm_num : (2:ℝ) < 3)] with n ⟨ρ, A, L, M⟩ h1 h2 h3 h4 f hf
  have J0 : 0 < J n := (s.crit n).1.1
  rw [← Finset.sum_coe_sort (Λ n)] at hf
  simp only [vS_ms] at hf
  have h := L.inv M h1 h3 h4 le_rfl h2 (f := fun x => f x.1) hf
  have m0 := L.m0
  have h' := h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Light1.L1_nn m0 _))
  rw [← Finset.sum_coe_sort (Λ n), ← Finset.sum_coe_sort (Λ n) fun x => vS (a n) x * |f x - 1 / τ n * ∑ z ∈ Λ n, vS (a n) z * (lowK (l n) (b n) (J n) (a n) (Λ n) x z * f z)|]
  simp only [vS_ms]
  refine h'.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold ap
  rw [← Finset.sum_coe_sort (Λ n)]
  simp only [low_Gs (s.quartic n) J0 (s.pos n) (Λ n) x]

/-- **Two lowest modes**, of the cube `N` and of the larger region `V`. -/
theorem close_core {l b J a C K U v0 v2 τ τ' : ℝ} {N : ℕ} {V : Finset Site} {u w : Site → ℝ} (a0 : 0 < a) (H : LkF l b J a C) (hN : 1 ≤ N) (sub : cube N ⊆ V) (hu : IsLow l b J a (cube N) u τ) (hw : IsLow l b J a V w τ')
    (gap : ∀ f : Site → ℝ, ∑ x ∈ cube N, vS a x * (u x * f x) = 0 → ∑ x ∈ cube N, vS a x * |f x| ≤ K * ∑ x ∈ cube N, vS a x * |f x - 1 / τ * ∑ z ∈ cube N, vS a z * (lowK l b J a (cube N) x z * f z)|)
    (K0 : 0 ≤ K) (U1 : 1 ≤ U) (uU : ∀ x ∈ cube N, u x ≤ U) (wU : ∀ x ∈ V, w x ≤ U) (t0 : 1 / 4 ≤ τ) (v00 : 0 < v0) (v1 : v0 ≤ volL a (cube N)) (hv2 : volL a V ≤ v2)
    {E : ℝ} (hE : 1 / (a ^ 2 * N) ≤ E) (hE' : volL a V - volL a (cube N) ≤ E) (sm : U ^ 2 * E ≤ v0 / 2) :
    τ ≤ τ' ∧ τ' - τ ≤ 4 * U ^ 2 * C / v0 * E ∧ ∑ x ∈ cube N, vS a x * |w x - u x| ≤ (U * ((1 + U ^ 2) + (U + U ^ 3) * (K * (4 * (4 * U ^ 2 * C / v0) * U * v2 + 8 * U * C))) / v0 * v2 + K * (4 * (4 * U ^ 2 * C / v0) * U * v2 + 8 * U * C)) * E := by
  have U0 : 0 < U := by linarith
  have C0 := H.C0
  have m0 : ∀ x, 0 < vS a x := fun x => by rw [vS_ms]; exact ms_pos a0 x
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have E0 : 0 ≤ E := le_trans (by positivity) hE
  set D := cube N with hD
  set v := volL a D with hv
  have vp : 0 < v := v00.trans_le v1
  have ve : ∀ S : Finset Site, volL a S = ∑ x ∈ S, vS a x := fun S => rfl
  have split : ∀ f : Site → ℝ, ∑ x ∈ V, f x = ∑ x ∈ V \ D, f x + ∑ x ∈ D, f x := fun f => (Finset.sum_sdiff sub).symm
  have tl : ∑ x ∈ V \ D, vS a x ≤ E := by have := split (vS a); rw [ve, hv, ve] at hE'; linarith
  have tl0 : 0 ≤ ∑ x ∈ V \ D, vS a x := Finset.sum_nonneg fun x _ => (m0 x).le
  set k := lowK l b J a D with hk
  set k' := lowK l b J a V with hk'
  have k0 : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ k x y := H.nn D
  have k0' : ∀ x ∈ V, ∀ y ∈ V, 0 ≤ k' x y := H.nn V
  have kk : ∀ x ∈ D, ∀ y ∈ D, k x y ≤ k' x y := H.mono D V sub
  have w0 := hw.nonneg
  have u0 := hu.nonneg
  have vV : v ≤ v2 := le_trans (by have := split (vS a); rw [hv, ve]; linarith [ve V]) hv2
  have uu : ∑ x ∈ D, vS a x * u x ^ 2 = v := hu.norm
  -- the eigenvalues
  have t1 : τ ≤ τ' := by
    have h := hw.largest fun x => if x ∈ D then u x else 0
    have e1 : ∑ x ∈ V, vS a x * (if x ∈ D then u x else 0) ^ 2 = v := by
      rw [split, Finset.sum_eq_zero fun x hx => by rw [ite_eq_right (Finset.mem_sdiff.1 hx).2]; ring, zero_add, ← uu]
      exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]
    have e2 : ∀ x, ∑ z ∈ V, vS a z * (lowK l b J a V x z * if z ∈ D then u z else 0) = ∑ z ∈ D, vS a z * (k' x z * u z) := fun x => by
      rw [split, Finset.sum_eq_zero fun x hx => by rw [ite_eq_right (Finset.mem_sdiff.1 hx).2]; ring, zero_add]
      exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx]
    rw [e1] at h
    simp only [e2] at h
    rw [split, Finset.sum_eq_zero fun x hx => by rw [ite_eq_right (Finset.mem_sdiff.1 hx).2]; ring, zero_add] at h
    have h2 : τ * v ≤ ∑ x ∈ D, vS a x * ((if x ∈ D then u x else 0) * ∑ z ∈ D, vS a z * (k' x z * u z)) := by
      rw [← uu, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [ite_eq_left hx]
      have := Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (kk x hx z hz) (u0 z hz)) (m0 z).le
      rw [hu.eigen x hx] at this
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (m0 x).le (u0 x hx))
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
    exact le_of_mul_le_mul_right (h2.trans h) vp
  -- the error in the equation
  set T : (Site → ℝ) → Site → ℝ := fun f x => ∑ z ∈ D, vS a z * (k x z * f z) with hT
  set e : Site → ℝ := fun x => τ' * w x - T w x with he
  have ee : ∀ x ∈ D, e x = ∑ z ∈ V \ D, vS a z * (k' x z * w z) + ∑ z ∈ D, vS a z * ((k' x z - k x z) * w z) := fun x hx => by
    have := hw.eigen x (sub hx)
    rw [split] at this
    simp only [he, hT]
    rw [← this, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun z _ => by ring
  have e0 : ∀ x ∈ D, 0 ≤ e x := fun x hx => by
    rw [ee x hx]
    refine add_nonneg (Finset.sum_nonneg fun z hz => ?_) (Finset.sum_nonneg fun z hz => ?_)
    · have hz := (Finset.mem_sdiff.1 hz).1
      exact mul_nonneg (m0 z).le (mul_nonneg (k0' x (sub hx) z hz) (w0 z hz))
    · exact mul_nonneg (m0 z).le (mul_nonneg (sub_nonneg.2 (kk x hx z hz)) (w0 z (sub hz)))
  have es : ∑ x ∈ D, vS a x * e x ≤ 2 * U * C * E := by
    have s1 : ∑ x ∈ D, vS a x * ∑ z ∈ V \ D, vS a z * (k' x z * w z) ≤ U * C * E := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc _ ≤ ∑ z ∈ V \ D, vS a z * (U * C) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hz := (Finset.mem_sdiff.1 hz).1
            have r : ∑ x ∈ D, vS a x * k' z x ≤ C := (Finset.sum_le_sum_of_subset_of_nonneg sub fun x hx _ => mul_nonneg (m0 x).le (k0' z hz x hx)).trans (H.row V z hz)
            have r0 : 0 ≤ ∑ x ∈ D, vS a x * k' z x := Finset.sum_nonneg fun x hx => mul_nonneg (m0 x).le (k0' z hz x (sub hx))
            have r2 := mul_le_mul_of_nonneg_left (mul_le_mul (wU z hz) r r0 U0.le) (m0 z).le
            refine le_trans (le_of_eq ?_) r2
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by rw [hk', H.symm V x z]; ring
        _ = (∑ z ∈ V \ D, vS a z) * (U * C) := by rw [Finset.sum_mul]
        _ ≤ E * (U * C) := mul_le_mul_of_nonneg_right tl (by positivity)
        _ = _ := by ring
    have s2 : ∑ x ∈ D, vS a x * ∑ z ∈ D, vS a z * ((k' x z - k x z) * w z) ≤ U * C * E := by
      calc _ ≤ ∑ x ∈ D, ∑ z ∈ D, U * (vS a x * (vS a z * (k' x z - k x z))) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun z hz => ?_
            have := mul_le_mul_of_nonneg_left (wU z (sub hz)) (mul_nonneg (m0 x).le (mul_nonneg (m0 z).le (sub_nonneg.2 (kk x hx z hz))))
            linarith
        _ = U * ∑ x ∈ D, ∑ z ∈ D, vS a x * (vS a z * (k' x z - k x z)) := by simp only [Finset.mul_sum]
        _ ≤ U * (C * (1 / (a ^ 2 * N))) := mul_le_mul_of_nonneg_left (H.cross N hN V sub) U0.le
        _ ≤ U * (C * E) := by gcongr
        _ = _ := by ring
    calc _ = ∑ x ∈ D, vS a x * ∑ z ∈ V \ D, vS a z * (k' x z * w z) + ∑ x ∈ D, vS a x * ∑ z ∈ D, vS a z * ((k' x z - k x z) * w z) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x hx => by rw [ee x hx]; ring
      _ ≤ _ := by linarith
  have es0 : 0 ≤ ∑ x ∈ D, vS a x * e x := Finset.sum_nonneg fun x hx => mul_nonneg (m0 x).le (e0 x hx)
  -- the norm of `w` in the cube
  set M := ∑ x ∈ D, vS a x * w x ^ 2 with hM
  have M1 : M ≤ volL a V ∧ volL a V - U ^ 2 * E ≤ M := by
    have h := split fun x => vS a x * w x ^ 2
    rw [hw.norm] at h
    have n0 : 0 ≤ ∑ x ∈ V \ D, vS a x * w x ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (m0 x).le (sq_nonneg _)
    have n1 : ∑ x ∈ V \ D, vS a x * w x ^ 2 ≤ U ^ 2 * E := by
      calc _ ≤ ∑ x ∈ V \ D, vS a x * U ^ 2 := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w0 x (Finset.mem_sdiff.1 hx).1) (wU x (Finset.mem_sdiff.1 hx).1) 2) (m0 x).le
        _ = (∑ x ∈ V \ D, vS a x) * U ^ 2 := by rw [Finset.sum_mul]
        _ ≤ E * U ^ 2 := mul_le_mul_of_nonneg_right tl (sq_nonneg _)
        _ = _ := mul_comm _ _
    constructor <;> linarith
  have vle : v ≤ volL a V := by have := split (vS a); rw [hv, ve, ve]; linarith
  have M0 : v0 / 2 ≤ M := by linarith [M1.2]
  -- the difference of the eigenvalues
  have t2 : τ' - τ ≤ 4 * U ^ 2 * C / v0 * E := by
    have h := hu.largest w
    have h1 : ∑ x ∈ D, vS a x * (w x * T w x) = τ' * M - ∑ x ∈ D, vS a x * (w x * e x) := by
      rw [hM, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [he]; ring
    have h2 : ∑ x ∈ D, vS a x * (w x * e x) ≤ U * (2 * U * C * E) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left es U0.le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (wU x (sub hx)) (e0 x hx)) (m0 x).le
      linarith
    change ∑ x ∈ D, vS a x * (w x * T w x) ≤ τ * M at h
    rw [h1] at h
    have h3 : (τ' - τ) * M ≤ U * (2 * U * C * E) := by linarith
    have h4 := mul_le_mul_of_nonneg_left M0 (sub_nonneg.2 t1)
    have h5 : (τ' - τ) * v0 ≤ 4 * U ^ 2 * C * E := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ v00]; exact h5
  refine ⟨t1, t2, ?_⟩
  set c1 := 4 * U ^ 2 * C / v0 with hc1
  have c10 : 0 ≤ c1 := by positivity
  -- the component along `u`
  set α := (∑ x ∈ D, vS a x * (u x * w x)) / v with hα
  have α0 : 0 ≤ α := div_nonneg (Finset.sum_nonneg fun x hx => mul_nonneg (m0 x).le (mul_nonneg (u0 x hx) (w0 x (sub hx)))) vp.le
  have α1 : α ≤ U ^ 2 := by
    rw [hα, div_le_iff₀ vp, hv, ve, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul (uU x hx) (wU x (sub hx)) (w0 x (sub hx)) U0.le) (m0 x).le
    linarith
  set f : Site → ℝ := fun x => w x - α * u x with hf
  have f0 : ∑ x ∈ D, vS a x * (u x * f x) = 0 := by
    have : ∑ x ∈ D, vS a x * (u x * f x) = ∑ x ∈ D, vS a x * (u x * w x) - α * ∑ x ∈ D, vS a x * u x ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by simp only [hf]; ring
    rw [this, uu, hα]; field_simp; ring
  have tp : 0 < τ := by linarith
  have eq : ∀ x ∈ D, f x - 1 / τ * T f x = -((τ' - τ) / τ) * w x + e x / τ := fun x hx => by
    have : T f x = T w x - α * T u x := by
      simp only [hT, hf]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ => by ring
    have h2 : T u x = τ * u x := hu.eigen x hx
    rw [this, h2]; simp only [hf, he]; field_simp; ring
  have F1 : ∑ x ∈ D, vS a x * |f x| ≤ K * ((4 * c1 * U * v2 + 8 * U * C) * E) := by
    refine (gap f f0).trans (mul_le_mul_of_nonneg_left ?_ K0)
    have b1 : ∀ x ∈ D, vS a x * |f x - 1 / τ * T f x| ≤ 4 * (c1 * E) * U * vS a x + 4 * (vS a x * e x) := fun x hx => by
      have i4 : 1 / τ ≤ 4 := by rw [div_le_iff₀ tp]; linarith
      have q1 : (τ' - τ) / τ ≤ 4 * (c1 * E) := by
        rw [div_eq_mul_one_div]
        calc _ ≤ c1 * E * 4 := mul_le_mul t2 i4 (by positivity) (by positivity)
          _ = _ := by ring
      have q0 : 0 ≤ (τ' - τ) / τ := div_nonneg (sub_nonneg.2 t1) tp.le
      have r1 : |f x - 1 / τ * T f x| ≤ 4 * (c1 * E) * U + 4 * e x := by
        rw [eq x hx]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg q0 (w0 x (sub hx)))]
          exact mul_le_mul q1 (wU x (sub hx)) (w0 x (sub hx)) (by positivity)
        · rw [abs_of_nonneg (div_nonneg (e0 x hx) tp.le), div_eq_mul_one_div]
          have := mul_le_mul_of_nonneg_left i4 (e0 x hx); linarith
      have := mul_le_mul_of_nonneg_left r1 (m0 x).le
      linarith
    refine (Finset.sum_le_sum b1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← ve]
    have := mul_le_mul_of_nonneg_left vV (by positivity : 0 ≤ 4 * (c1 * E) * U)
    change 4 * (c1 * E) * U * v + _ ≤ _
    linarith
  set F := K * (4 * c1 * U * v2 + 8 * U * C) with hF
  have v20 : 0 < v2 := vp.trans_le vV
  have F0 : 0 ≤ F := by positivity
  have F1' : ∑ x ∈ D, vS a x * |f x| ≤ F * E := F1.trans (le_of_eq (by rw [hF]; ring))
  have fb : ∀ x ∈ D, |f x| ≤ U + U ^ 3 := fun x hx => by
    have a1 := w0 x (sub hx); have a2 := wU x (sub hx); have a3 := u0 x hx; have a4 := uU x hx
    have a5 : α * u x ≤ U ^ 2 * U := mul_le_mul α1 a4 a3 (sq_nonneg _)
    have a6 := mul_nonneg α0 a3
    have a7 : 0 ≤ U ^ 3 := by positivity
    simp only [hf]; rw [abs_le]; constructor <;> nlinarith
  have F2 : ∑ x ∈ D, vS a x * f x ^ 2 ≤ (U + U ^ 3) * (F * E) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left F1' (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fb x hx) (abs_nonneg (f x))) (m0 x).le
    rw [abs_mul_abs_self] at this
    linarith
  have F20 : 0 ≤ ∑ x ∈ D, vS a x * f x ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (m0 x).le (sq_nonneg _)
  have pyth : M = α ^ 2 * v + ∑ x ∈ D, vS a x * f x ^ 2 := by
    have : ∑ x ∈ D, vS a x * w x ^ 2 = α ^ 2 * ∑ x ∈ D, vS a x * u x ^ 2 + 2 * α * ∑ x ∈ D, vS a x * (u x * f x) + ∑ x ∈ D, vS a x * f x ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [hf]; ring
    rw [hM, this, f0, uu]; ring
  have α2 : |α - 1| ≤ ((1 + U ^ 2) + (U + U ^ 3) * F) * E / v0 := by
    have b1 : |α ^ 2 - 1| * v ≤ ((1 + U ^ 2) + (U + U ^ 3) * F) * E := by
      have ab : |α ^ 2 - 1| * v = |(α ^ 2 - 1) * v| := by rw [abs_mul, abs_of_pos vp]
      rw [ab, abs_le]
      have : 0 ≤ U ^ 2 * E := by positivity
      have : 0 ≤ (U + U ^ 3) * (F * E) := by positivity
      constructor <;> nlinarith [M1.1, M1.2]
    have b2 : |α - 1| ≤ |α ^ 2 - 1| := by
      have : α ^ 2 - 1 = (α - 1) * (α + 1) := by ring
      rw [this, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [le_div_iff₀ v00]
    exact (mul_le_mul b2 v1 v00.le (abs_nonneg _)).trans b1
  calc _ ≤ ∑ x ∈ D, (vS a x * |f x| + |α - 1| * U * vS a x) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have : w x - u x = f x + (α - 1) * u x := by simp only [hf]; ring
        have h1 : |w x - u x| ≤ |f x| + |α - 1| * U := by
          rw [this]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_of_nonneg (u0 x hx)]; exact mul_le_mul_of_nonneg_left (uU x hx) (abs_nonneg _)
        have := mul_le_mul_of_nonneg_left h1 (m0 x).le
        linarith
    _ = ∑ x ∈ D, vS a x * |f x| + |α - 1| * U * v := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ve]
    _ ≤ F * E + ((1 + U ^ 2) + (U + U ^ 3) * F) * E / v0 * U * v2 := add_le_add F1' (mul_le_mul (mul_le_mul_of_nonneg_right α2 U0.le) vV vp.le (by positivity))
    _ = _ := by ring

end FlatTriviality
