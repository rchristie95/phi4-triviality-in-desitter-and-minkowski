module

public import DSTriviality.BridgeFull
public import DSTriviality.LowInfUnif
public import DSTriviality.MassMode
public import DSTriviality.StatementSpherePaper

/-!
# Light fields with the lowest mode in the average: the statement of `StatementSpherePaper.lean`

The two averages differ by `λ^{1/4} V⁻¹∫(u - 1)χ`, whose second moment tends to zero uniformly in the region (`close_seq`).  The masses with the exact second moment exist by `exact_massW`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

lemma ampY_Lf (l J a : ℝ) (V : Finset Site) (u φ : Site → ℝ) : ampY l J a V u φ = √√(lamL l J) / volL a V * Lf J a V u φ := by
  unfold ampY ampL Lf; ring

lemma sqU_QM {l b J a A : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (u : Site → ℝ) (V : Finset Site) : sqU l b J a (2 - A) u V = √(lamL l J) / volL a V ^ 2 * QM l b J a u A V := by
  unfold sqU QM
  have e : ∀ φ, ampY l J a V u φ ^ 2 = √(lamL l J) / volL a V ^ 2 * Lf J a V u φ ^ 2 := fun φ => by
    rw [ampY_Lf, mul_pow, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  simp only [e]
  rw [to_all hl J0 a0, to_all hl J0 a0, avg_smul']

/-- The function that is tested in `cosU`. -/
noncomputable def rhoU (l J a : ℝ) (V : Finset Site) (u : Site → ℝ) (s : ℝ) (f : S4 → ℝ) (x : Site) : ℝ := rhoL l J a V u s f x + s * (√√(lamL l J) / volL a V) * (u x - 1)

lemma obsU (l J a : ℝ) (V : Finset Site) (u : Site → ℝ) (s : ℝ) (f : S4 → ℝ) (φ : Site → ℝ) : s * ampY l J a V u φ + psiL J a V u f φ = Lf J a V (rhoU l J a V u s f) φ := by
  unfold rhoU
  rw [Lf_add, ← obs, Lf_smul, Lf_sub, ampY_Lf, avgL_Lf]; ring

lemma QM_smul {l b J a : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (c : ℝ) (ρ : Site → ℝ) (A : ℝ) (V : Finset Site) : QM l b J a (fun x => c * ρ x) A V = c ^ 2 * QM l b J a ρ A V := by
  unfold QM
  simp only [Lf_smul, mul_pow]
  rw [to_all hl J0 a0, to_all hl J0 a0, avg_smul']

/-- **The two averages are close**, uniformly in the region. -/
theorem closeC {l b J a m : ℕ → ℝ} {N : ℕ → ℕ} {R : ℝ} (s1 : CubeSeq l b J a (fun n => 2 - m n) N R) (B1 : BigCube l J a N) {w : ℕ → Site → ℝ} {U : ℝ} (U0 : 0 ≤ U) (wU : ∀ᶠ n in atTop, ∀ x, |w n x| ≤ U) {δ : ℕ → ℝ} (dt : Tendsto δ atTop (𝓝 0))
    (one : ∀ᶠ n in atTop, ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * |w n x - 1| ≤ δ n) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K) {d : ℝ} (d0 : 0 < d) :
    ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → √(lamL (l n) (J n)) / volL (a n) Λ ^ 2 * QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m n) Λ ≤ d := by
  have I0 := I4_pos
  have mA : ∀ n, m n = 2 - (2 - m n) := fun n => by ring
  rw [funext mA] at hS
  obtain ⟨C, Q, C0, ev⟩ := facts_core s1 B1 hS
  have R0 := s1.R0
  set c := (2 / I4) ^ 2 * ((U + 1) * (R * C)) with hc
  have ct : Tendsto (fun n => c * δ n) atTop (𝓝 0) := by simpa using dt.const_mul c
  filter_upwards [ev, wU, one, ct.eventually_le_const d0] with n ⟨_, F, _⟩ h1 h2 h3 Λ hΛ
  have hl := s1.quartic n; have a0 := s1.pos n; have J0 : 0 < J n := (s1.crit n).1.1
  have F := F Λ hΛ
  have r0 := Real.sqrt_nonneg (lamL (l n) (J n))
  have V0 : 0 < volL (a n) Λ := lt_of_lt_of_le (half_pos I0) F.vL
  have U1 : 0 < U + 1 := by linarith
  have m0 : ∀ x, 0 ≤ vS (a n) x := fun x => by rw [vS_ms]; exact (ms_pos a0 x).le
  have k := F.l1 (fun x => 1 / (U + 1) * (w n x - 1)) fun x => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (U + 1)), one_div_mul_eq_div, div_le_one U1]
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith [h1 x])
  have e1 : ∑ x ∈ Λ, vS (a n) x * |1 / (U + 1) * (w n x - 1)| = 1 / (U + 1) * ∑ x ∈ Λ, vS (a n) x * |w n x - 1| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (U + 1))]; ring
  change QM (l n) (b n) (J n) (a n) (fun x => 1 / (U + 1) * (w n x - 1)) (2 - m n) Λ ≤ _ at k
  rw [QM_smul hl J0 a0, e1] at k
  set q := QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m n) Λ
  have q0 : 0 ≤ q := QM_nn hl J0 a0 _ _
  have RQ : 0 ≤ R * Q n := mul_nonneg R0.le F.Q0
  have k1 : q ≤ (U + 1) * (δ n * (R * Q n)) := by
    have h := k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2 Λ) (by positivity)) RQ)
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (U + 1))
    have e2 : (U + 1) ^ 2 * ((1 / (U + 1)) ^ 2 * q) = q := by field_simp
    have e3 : (U + 1) ^ 2 * (1 / (U + 1) * δ n * (R * Q n)) = (U + 1) * (δ n * (R * Q n)) := by field_simp
    rwa [e2, e3] at h'
  have δ0 : 0 ≤ δ n := by simpa using h2 ∅
  have vi : 1 / volL (a n) Λ ^ 2 ≤ (2 / I4) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ (half_pos I0).le F.vL 2
    linarith
  calc _ = 1 / volL (a n) Λ ^ 2 * (√(lamL (l n) (J n)) * q) := by ring
    _ ≤ (2 / I4) ^ 2 * (√(lamL (l n) (J n)) * ((U + 1) * (δ n * (R * Q n)))) := mul_le_mul vi (mul_le_mul_of_nonneg_left k1 r0) (by positivity) (by positivity)
    _ = (2 / I4) ^ 2 * ((U + 1) * (δ n * (R * (√(lamL (l n) (J n)) * Q n)))) := by ring
    _ ≤ (2 / I4) ^ 2 * ((U + 1) * (δ n * (R * C))) := by have := F.QC; gcongr
    _ = c * δ n := by rw [hc]; ring
    _ ≤ d := h3

theorem close_seq {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s1 : SeqLight l b J a N fun n => cube (N n)) (B1 : BigCube l J a N) {w : ℕ → Site → ℝ} {U : ℝ} (U0 : 0 ≤ U) (wU : ∀ᶠ n in atTop, ∀ x, |w n x| ≤ U) {δ : ℕ → ℝ} (dt : Tendsto δ atTop (𝓝 0))
    (one : ∀ᶠ n in atTop, ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * |w n x - 1| ≤ δ n) {m : ℕ → ℝ} (m0 : Tendsto m atTop (𝓝 0)) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K) {d : ℝ} (d0 : 0 < d) :
    ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → √(lamL (l n) (J n)) / volL (a n) Λ ^ 2 * QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m n) Λ ≤ d := by
  obtain ⟨R, S⟩ := cube_seq s1 (A := fun n => 2 - m n) (by simpa using m0.const_sub 2)
  exact closeC S B1 U0 wU dt one hS d0

/-- **The masses with the exact second moment of `Y`** on the infinite lattice, near given masses `M`. -/
theorem exact_coreW {l b J a M : ℕ → ℝ} {N : ℕ → ℕ} (hl : ∀ n, 0 < l n) (J0 : ∀ n, 0 < J n) (a0 : ∀ n, 0 < a n) (lim : Tendsto a atTop (𝓝 0))
    (le2 : ∀ θ : ℝ, ∀ᶠ n in atTop, M n + θ * √(lamL (l n) (J n)) ≤ 2)
    (lip : ∀ᶠ n in atTop, ∃ R A₂ : ℝ, 0 ≤ R ∧ 2 - (M n + -1 * √(lamL (l n) (J n))) ≤ A₂ ∧ ∀ {A A' : ℝ} (V : Finset Site), 0 ≤ A → A ≤ A' → A' ≤ A₂ →
      1 / (1 + SV (l n) (b n) (J n) (a n) A V) - R * (A' - A) ≤ 1 / (1 + SV (l n) (b n) (J n) (a n) A' V)) {κ : ℝ}
    (sm : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |sqL (l n) (b n) (J n) (a n) (M n + θ * √(lamL (l n) (J n))) Λ - meanL (κ + θ) fun y => y ^ 2| < ε)
    {w : ℕ → Site → ℝ} {U : ℝ} (hw : ∀ᶠ n in atTop, ∀ x, 0 ≤ w n x ∧ w n x ≤ U)
    (smW : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |sqU (l n) (b n) (J n) (a n) (M n + θ * √(lamL (l n) (J n))) (w n) Λ - meanL (κ + θ) fun y => y ^ 2| < ε) :
    ∃ m : ℕ → ℝ, (∀ᶠ n in atTop, Tendsto (sqU (l n) (b n) (J n) (a n) (m n) (w n)) atTop (𝓝 (meanL κ fun y => y ^ 2))) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |m n - M n| ≤ ε * √(lamL (l n) (J n)) := by
  have I0 := I4_pos
  have r0 : ∀ n, 0 < √(lamL (l n) (J n)) := fun n => Real.sqrt_pos.2 (lam_pos (hl n) (J0 n))
  obtain ⟨_, a₂, _, a20, _, hv⟩ := vol_ev one_pos
  set ς := meanL κ fun y => y ^ 2 with hς
  have ς0 : 0 < ς := by rw [hς, meanL_eq]; exact qav_pos I0 _
  have anti : ∀ {x y : ℝ}, x < y → meanL y (fun y => y ^ 2) < meanL x fun y => y ^ 2 := fun {x y} h => by
    rw [meanL_eq, meanL_eq]; exact qav_anti I0 (mul_lt_mul_of_pos_right h I0)
  have side : ∀ ε : ℝ, 0 < ε → ∃ z z' : ℝ, z < ς ∧ ς < z' ∧ ∀ᶠ n in atTop, ∀ V : Finset Site, cube (N n) ⊆ V →
      sqU (l n) (b n) (J n) (a n) (M n + ε * √(lamL (l n) (J n))) (w n) V ≤ z ∧ z' ≤ sqU (l n) (b n) (J n) (a n) (M n + -ε * √(lamL (l n) (J n))) (w n) V := fun ε ε0 => by
    obtain ⟨z, z1, z2⟩ := exists_between (anti (by linarith : κ < κ + ε))
    obtain ⟨z', w1, w2⟩ := exists_between (anti (by linarith : κ + -ε < κ))
    refine ⟨z, z', z2, w1, ?_⟩
    filter_upwards [smW ε (z - meanL (κ + ε) fun y => y ^ 2) (by linarith), smW (-ε) ((meanL (κ + -ε) fun y => y ^ 2) - z') (by linarith)] with n h1 h2 V hV
    have k1 := (abs_lt.1 (h1 V hV)).2; have k2 := (abs_lt.1 (h2 V hV)).1
    exact ⟨by linarith, by linarith⟩
  have ex : ∀ᶠ n in atTop, ∃ m : ℝ, |m - M n| ≤ 1 * √(lamL (l n) (J n)) ∧ Tendsto (sqU (l n) (b n) (J n) (a n) m (w n)) atTop (𝓝 ς) := by
    obtain ⟨z, z', z1, w1, ev⟩ := side 1 one_pos
    filter_upwards [ev, lip, lim.eventually_le_const a20, le2 1, hw, sm (-1) 1 one_pos] with n h1 ⟨R, A₂, R0, h5, lip⟩ h3 h4 hw hb
    have hn := hl n; have Jn := J0 n; have an := a0 n; have rn := r0 n
    have w0 := fun x => (hw x).1
    have vI : ∀ V : Finset Site, volL (a n) V ≤ I4 + 1 := fun V => by
      have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
      rw [ve]; exact (hv (a n) an h3 V).1
    obtain ⟨v, v0, vt, vle⟩ := vol_lim an ⟨I4 + 1, vI⟩
    have vp : ∀ V : Finset Site, V.Nonempty → 0 < volL (a n) V := fun V hV => by
      have ve : volL (a n) V = ∑ x ∈ V, ms (a n) x := by unfold volL; simp only [ms_cf]
      rw [ve]; exact Finset.sum_pos (fun x _ => ms_pos an x) hV
    have cn : (cube (N n)).Nonempty := cube_ne _
    set X := ς * v ^ 2 / √(lamL (l n) (J n)) with hX
    have Qe : ∀ A V, V.Nonempty → QM (l n) (b n) (J n) (a n) (w n) A V = sqU (l n) (b n) (J n) (a n) (2 - A) (w n) V * volL (a n) V ^ 2 / √(lamL (l n) (J n)) := fun A V hV => by
      have := vp V hV
      rw [sqU_QM hn Jn an]; field_simp
    have Se : ∀ A V, V.Nonempty → SV (l n) (b n) (J n) (a n) A V = sqL (l n) (b n) (J n) (a n) (2 - A) V * volL (a n) V ^ 2 / √(lamL (l n) (J n)) := fun A V hV => by
      have := vp V hV
      rw [sqL_SV _ _ _ _ _ hn Jn an]; field_simp
    set k := (meanL (κ + -1) fun y => y ^ 2) + 1 with hk
    have k0 : 0 < k := by rw [hk, meanL_eq]; have := qav_pos I0 ((κ + -1) * I4); linarith
    have bK : ∀ V, SV (l n) (b n) (J n) (a n) (2 - (M n + -1 * √(lamL (l n) (J n)))) V ≤ k * (I4 + 1) ^ 2 / √(lamL (l n) (J n)) := fun V => by
      refine (SV_sub hn Jn an (by linarith) (Finset.subset_union_left : V ⊆ V ∪ cube (N n))).trans ?_
      have ne : (V ∪ cube (N n)).Nonempty := cn.mono Finset.subset_union_right
      rw [Se _ _ ne, sub_sub_cancel]
      have := (abs_lt.1 (hb (V ∪ cube (N n)) Finset.subset_union_right)).2
      exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) (pow_le_pow_left₀ (vp _ ne).le (vI _) 2) (sq_nonneg _) k0.le) rn.le
    have b1 : ∀ V, QM (l n) (b n) (J n) (a n) (w n) (2 - (M n + 1 * √(lamL (l n) (J n)))) V ≤ X := fun V => by
      refine (QM_sub hn Jn an w0 (by linarith) (Finset.subset_union_left : V ⊆ V ∪ cube (N n))).trans ?_
      have ne : (V ∪ cube (N n)).Nonempty := cn.mono Finset.subset_union_right
      rw [Qe _ _ ne, sub_sub_cancel, hX]
      refine div_le_div_of_nonneg_right (mul_le_mul ((h1 _ Finset.subset_union_right).1.trans z1.le) (pow_le_pow_left₀ (vp _ ne).le (vle _) 2) (sq_nonneg _) ς0.le) rn.le
    have b2 : ∃ V, X ≤ QM (l n) (b n) (J n) (a n) (w n) (2 - (M n + -1 * √(lamL (l n) (J n)))) V := by
      have t := (vt.pow 2).const_mul z'
      obtain ⟨V, k1, k2⟩ := ((t.eventually_const_le (mul_lt_mul_of_pos_right w1 (pow_pos v0 2))).and (eventually_ge_atTop (cube (N n)))).exists
      refine ⟨V, ?_⟩
      rw [Qe _ _ (cn.mono k2), sub_sub_cancel, hX]
      exact div_le_div_of_nonneg_right (k1.trans (mul_le_mul_of_nonneg_right (h1 V k2).2 (sq_nonneg _))) rn.le
    obtain ⟨A, A1, A2, lim⟩ := exact_massW hn Jn an w0 (fun x => (hw x).2) R0 lip (by linarith) (by linarith) (by linarith) bK b1 b2
    refine ⟨2 - A, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    have t := ((tendsto_const_nhds (x := √(lamL (l n) (J n)))).div (vt.pow 2) (pow_pos v0 2).ne').mul lim
    have e : √(lamL (l n) (J n)) / v ^ 2 * X = ς := by rw [hX]; field_simp
    rw [e] at t
    exact t.congr fun V => (sqU_QM hn Jn an _ V).symm
  obtain ⟨m, hm⟩ := ex.choice
  refine ⟨m, hm.mono fun n h => h.2, fun ε ε0 => ?_⟩
  obtain ⟨z, z', z1, w1, ev⟩ := side ε ε0
  filter_upwards [ev, hm, le2 ε, le2 1, hw] with n h1 ⟨h2, h3⟩ h4 h5 hw
  have hn := hl n; have Jn := J0 n; have an := a0 n
  have mono : ∀ {x y : ℝ} (V : Finset Site), x ≤ y → y ≤ 2 → sqU (l n) (b n) (J n) (a n) y (w n) V ≤ sqU (l n) (b n) (J n) (a n) x (w n) V := fun {x y} V h h' => by
    have k := QM_mass (b := b n) hn Jn an (fun x => (hw x).1) (A := 2 - y) (A' := 2 - x) (by linarith) (by linarith) V
    have k1 := sqU_QM (b := b n) (A := 2 - y) hn Jn an (w n) V
    have k2 := sqU_QM (b := b n) (A := 2 - x) hn Jn an (w n) V
    rw [sub_sub_cancel] at k1 k2
    rw [k1, k2]; exact mul_le_mul_of_nonneg_left k (by positivity)
  rw [abs_le]
  constructor
  · by_contra hc
    refine absurd w1 (not_lt.2 (ge_of_tendsto h3 ?_))
    filter_upwards [eventually_ge_atTop (cube (N n))] with V hV
    exact (h1 V hV).2.trans (mono V (by linarith [not_le.1 hc]) (by have := r0 n; have := mul_pos ε0 this; linarith))
  · by_contra hc
    refine absurd z1 (not_lt.2 (le_of_tendsto h3 ?_))
    filter_upwards [eventually_ge_atTop (cube (N n))] with V hV
    exact (mono V (by linarith [not_le.1 hc]) (by linarith [(abs_le.1 h2).2])).trans (h1 V hV).1

/-- **The infinite lattice** at a fixed `n`: `cosU` converges if `cosL` does for all functions. -/
theorem limU {l b J a m U K : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (hm : m ≤ 2) {w : Site → ℝ} {τ : ℝ} (L : IsLowInf l b J a w τ) (wU : ∀ x, |w x| ≤ U) {V0 : Finset Site} (hK : ∀ V, V0 ⊆ V → SV l b J a (2 - m) V ≤ K)
    (h : ∀ {f : S4 → ℝ} {D : ℝ}, 0 ≤ D → (∀ p, |f p| ≤ D) → ∀ t : ℝ, ∃ X : ℝ, Tendsto (cosL l b J a m w t f) atTop (𝓝 X)) {f : S4 → ℝ} {D : ℝ} (D0 : 0 ≤ D) (hf : ∀ p, |f p| ≤ D) (s : ℝ) :
    ∃ X : ℝ, Tendsto (cosU l b J a m w s f) atTop (𝓝 X) := by
  have m0 : ∀ x, 0 < vS a x := fun x => by rw [vS_ms]; exact ms_pos a0 x
  have U0 : 0 ≤ U := (abs_nonneg _).trans (wU 0)
  have q0 : 0 < √√(lamL l J) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (lam_pos hl J0))
  set v := ∑' x, vS a x with hv
  have vt : Tendsto (volL a) atTop (𝓝 v) := L.vol.hasSum
  have v0 : 0 < v := L.vol.tsum_pos (fun x => (m0 x).le) 0 (m0 0)
  -- the integral of the mode
  have sw : Summable fun x => vS a x * w x := Summable.of_nonneg_of_le (fun x => mul_nonneg (m0 x).le (L.nonneg x)) (fun x => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (wU x)) (m0 x).le) (L.vol.mul_right U)
  set W := ∑' x, vS a x * w x with hW
  have Wt : Tendsto (fun V : Finset Site => ∑ x ∈ V, vS a x * w x) atTop (𝓝 W) := sw.hasSum
  have W0 : 0 < W := by
    obtain ⟨x, hx⟩ : ∃ x, w x ≠ 0 := by
      by_contra! hc
      have := L.norm
      simp only [hc] at this
      have := this.unique (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; exact hasSum_zero)
      exact v0.ne' this
    exact sw.tsum_pos (fun x => mul_nonneg (m0 x).le (L.nonneg x)) x (mul_pos (m0 x) (lt_of_le_of_ne (L.nonneg x) (Ne.symm hx)))
  set c := s * √√(lamL l J) / W with hc
  obtain ⟨X, hX⟩ := h (f := fun p => f p - c) (D := D + |c|) (by positivity) (fun p => (abs_sub _ _).trans (add_le_add (hf p) le_rfl)) (s * v / W)
  refine ⟨X, ?_⟩
  set η : Finset Site → ℝ := fun V => |c| * |1 - v / volL a V| + |c| * |(W - ∑ x ∈ V, vS a x * w x) / volL a V| * U with hη
  have ηt : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun V => 1 - v / volL a V) atTop (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := v)).div vt v0.ne').const_sub 1
      rw [div_self v0.ne', sub_self] at h; exact h
    have h2 : Tendsto (fun V : Finset Site => (W - ∑ x ∈ V, vS a x * w x) / volL a V) atTop (𝓝 0) := by
      have h := (Wt.const_sub W).div vt v0.ne'
      rw [sub_self, zero_div] at h; exact h
    simpa using (h1.abs.const_mul |c|).add ((h2.abs.const_mul |c|).mul_const U)
  have diff : Tendsto (fun V => cosU l b J a m w s f V - cosL l b J a m w (s * v / W) (fun p => f p - c) V) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    have t : Tendsto (fun V => η V ^ 2 * K / (ε / 2)) atTop (𝓝 0) := by simpa using ((ηt.pow 2).mul_const K).div_const (ε / 2)
    filter_upwards [t.eventually_lt_const (half_pos ε0), eventually_ge_atTop V0, vt.eventually_const_lt v0] with V h1 h2 V1
    rw [Real.dist_eq, sub_zero]
    unfold cosU cosL
    simp only [obsU, obs]
    have k := site_cos (b := b) hl J0 a0 V (2 - m) (rhoU l J a V w s f) (rhoL l J a V w (s * v / W) fun p => f p - c) (half_pos ε0)
    rw [sub_sub_cancel] at k
    refine k.trans_lt ?_
    have k2 := QM_abs (b := b) hl J0 a0 (ρ := fun x => rhoU l J a V w s f x - rhoL l J a V w (s * v / W) (fun p => f p - c) x) (η := η V) (fun x => ?_) (A := 2 - m) (by linarith) V
    · unfold QM at k2
      rw [sub_sub_cancel] at k2
      have k3 := k2.trans (mul_le_mul_of_nonneg_left (hK V h2) (sq_nonneg (η V)))
      have := div_le_div_of_nonneg_right k3 (half_pos ε0).le
      linarith
    · have e : rhoU l J a V w s f x - rhoL l J a V w (s * v / W) (fun p => f p - c) x = c * (1 - v / volL a V) + c * ((W - ∑ x ∈ V, vS a x * w x) / volL a V) * w x := by
        unfold rhoU rhoL
        have e1 : ∑ z ∈ V, vS a z * ((f (stereo fun i => a * z i) - c) * w z) = ∑ z ∈ V, vS a z * (f (stereo fun i => a * z i) * w z) - c * ∑ z ∈ V, vS a z * w z := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        have e2 : s * √√(lamL l J) = c * W := by rw [hc]; field_simp
        have e3 : s * v / W * (√√(lamL l J) / volL a V) = c * v / volL a V := by rw [hc]; field_simp
        have e4 : s * (√√(lamL l J) / volL a V) = c * W / volL a V := by rw [← e2]; ring
        rw [e1, e3, e4]; field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (wU x) (by positivity)
  simpa using diff.add hX

/-- **Theorem `thm:light`**, as it is stated in the paper. -/
theorem light_paper : LightPaper := by
  intro l b J a s
  have I0 := I4_pos
  have hl := s.quartic
  have a0 := s.pos
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => lam_pos (hl n) (J0 n)
  have r0 : ∀ n, 0 < √(lamL (l n) (J n)) := fun n => Real.sqrt_pos.2 (L0 n)
  have rt : Tendsto (fun n => √(lamL (l n) (J n))) atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto 0).comp (inf_lam s).1; rw [Real.sqrt_zero] at h; exact h
  obtain ⟨N, w, σ, U, e, size, s1, B1, U0, ev, σt, et, one, core⟩ := full_core s
  have m0 : ∀ n x, 0 ≤ vS (a n) x := fun n x => by rw [vS_ms]; exact (ms_pos (a0 n) x).le
  have t0 : ∀ n x, 0 ≤ vS (a n) x * (w n x - 1) ^ 2 := fun n x => mul_nonneg (m0 n x) (sq_nonneg _)
  have sone : ∀ᶠ n in atTop, Summable fun x => vS (a n) x * (w n x - 1) ^ 2 := one.mono fun n h => summable_of_sum_le (t0 n) h
  -- in `L¹`
  set δ : ℕ → ℝ := fun n => √((I4 + 1) * e n) with hδ
  have dt : Tendsto δ atTop (𝓝 0) := by have h := (Real.continuous_sqrt.tendsto _).comp (et.const_mul (I4 + 1)); rw [mul_zero, Real.sqrt_zero] at h; exact h
  have one1 : ∀ᶠ n in atTop, ∀ S : Finset Site, ∑ x ∈ S, vS (a n) x * |w n x - 1| ≤ δ n := by
    obtain ⟨_, a₂, _, a20, _, hv⟩ := vol_ev one_pos
    filter_upwards [one, s.lim.eventually_le_const a20] with n h1 h2 S
    refine Real.le_sqrt_of_sq_le ?_
    have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => √(vS (a n) x)) fun x => √(vS (a n) x) * |w n x - 1|
    have c1 : ∀ x, √(vS (a n) x) * (√(vS (a n) x) * |w n x - 1|) = vS (a n) x * |w n x - 1| := fun x => by rw [← mul_assoc, Real.mul_self_sqrt (m0 n x)]
    have c2 : ∀ x, (√(vS (a n) x) * |w n x - 1|) ^ 2 = vS (a n) x * (w n x - 1) ^ 2 := fun x => by rw [mul_pow, Real.sq_sqrt (m0 n x), sq_abs]
    simp only [c1, c2, Real.sq_sqrt (m0 n _)] at cs
    refine cs.trans ?_
    have h3 : ∑ x ∈ S, vS (a n) x ≤ I4 + 1 := by simp only [vS_ms]; exact (hv (a n) (a0 n) h2 S).1
    exact mul_le_mul h3 (h1 S) (Finset.sum_nonneg fun x _ => t0 n x) (by positivity)
  have wU : ∀ᶠ n in atTop, ∀ x, |w n x| ≤ U := ev.mono fun n h => h.2
  -- the laws
  have lawU : ∀ (κ : ℝ) (m : ℕ → ℝ), Tendsto m atTop (𝓝 0) → (∀ f : ℝ → ℝ, Continuous f → (∃ C c : ℝ, ∀ y, |f y| ≤ C * Real.exp (c * |y|)) →
      Tendsto (fun n => gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) fun φ => f (avgL (l n) (J n) (a n) (cube (N n)) φ)) atTop (𝓝 (meanL κ f))) → LawU l b J a N w m κ := fun κ m mt law F hF c t => by
    have H := core κ m mt law
    have hS := (law (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
    obtain ⟨D, D0, hD⟩ := gLap_bd hF
    have fD : ∀ p : S4, |(fun p : S4 => -sphLap F p + c) p| ≤ D + |c| := fun p => (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact (hD p).2.1) le_rfl)
    have D0' : 0 ≤ D + |c| := by positivity
    set X := Real.exp (-(∫ p : S4, F p * -sphLap F p ∂area) / 2) * meanL κ fun y => Real.cos (t * y) with hX
    have cl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |cosU (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ - X| < ε := fun ε ε0 => by
      filter_upwards [(H.modes F hF c t).1 (ε / 2) (half_pos ε0), close_seq s1 B1 U0 wU dt one1 mt hS (d := (ε / 4) ^ 2 / (t ^ 2 + 1)) (by positivity)] with n h1 h2 Λ hΛ
      have q1 := (h1 Λ hΛ).1
      have q2 := site_cos (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m n) (rhoU (l n) (J n) (a n) Λ (w n) t fun p => -sphLap F p + c) (rhoL (l n) (J n) (a n) Λ (w n) t fun p => -sphLap F p + c) (by positivity : 0 < ε / 4)
      have e1 : (fun x => rhoU (l n) (J n) (a n) Λ (w n) t (fun p => -sphLap F p + c) x - rhoL (l n) (J n) (a n) Λ (w n) t (fun p => -sphLap F p + c) x) = fun x => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * (w n x - 1) := by
        ext x; unfold rhoU; ring
      rw [e1] at q2
      change _ ≤ QM (l n) (b n) (J n) (a n) (fun x => t * (√√(lamL (l n) (J n)) / volL (a n) Λ) * (w n x - 1)) (2 - m n) Λ / (ε / 4) + ε / 4 at q2
      rw [QM_smul (hl n) (J0 n) (a0 n), sub_sub_cancel] at q2
      have e2 : (t * (√√(lamL (l n) (J n)) / volL (a n) Λ)) ^ 2 = t ^ 2 * (√(lamL (l n) (J n)) / volL (a n) Λ ^ 2) := by rw [mul_pow, div_pow, Real.sq_sqrt (r0 n).le]
      rw [e2, mul_assoc] at q2
      have q3 : t ^ 2 * (√(lamL (l n) (J n)) / volL (a n) Λ ^ 2 * QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m n) Λ) / (ε / 4) ≤ ε / 4 := by
        rw [div_le_iff₀ (by positivity)]
        refine (mul_le_mul_of_nonneg_left (h2 Λ hΛ) (sq_nonneg t)).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (ε / 4)]
      have q4 : |cosU (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ - cosL (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ| ≤ ε / 4 + ε / 4 := by
        unfold cosU cosL
        simp only [obsU, obs]
        linarith
      have := abs_sub_le (cosU (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ) (cosL (l n) (b n) (J n) (a n) (m n) (w n) t (fun p => -sphLap F p + c) Λ) X
      linarith
    have r2 : ∀ᶠ n in atTop, ∃ L : ℝ, Tendsto (cosU (l n) (b n) (J n) (a n) (m n) (w n) t fun p => -sphLap F p + c) atTop (𝓝 L) := by
      filter_upwards [lim_all' s1 B1 mt hS, ev, mt.eventually_le_const two_pos, H.avg (fun y => y ^ 2) (by fun_prop) sq_growth 1 one_pos, vol_ok s1] with n h1 h2 h3 h4 h5
      refine limU (V0 := cube (N n)) (K := ((meanL κ fun y => y ^ 2) + 1) * (I4 + 1) ^ 2 / √(lamL (l n) (J n))) (hl n) (J0 n) (a0 n) h3 h2.1 h2.2 (fun V hV => ?_) (fun D0 hf t => h1 U0 D0 hf t (w n) h2.2) D0' fD t
      have v0 : 0 < volL (a n) V := by linarith [(h5 V hV).1]
      have k := (abs_lt.1 (h4 V hV)).2
      change sqL (l n) (b n) (J n) (a n) (m n) V - _ < _ at k
      have k1 := sqL_SV (l n) (b n) (J n) (a n) (2 - m n) (hl n) (J0 n) (a0 n) V
      rw [sub_sub_cancel] at k1
      have k2 : SV (l n) (b n) (J n) (a n) (2 - m n) V = sqL (l n) (b n) (J n) (a n) (m n) V * volL (a n) V ^ 2 / √(lamL (l n) (J n)) := by
        have := r0 n
        rw [k1]; field_simp
      rw [k2]
      have kp : 0 < (meanL κ fun y => y ^ 2) + 1 := by rw [meanL_eq]; have := qav_pos I0 (κ * I4); linarith
      exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) (pow_le_pow_left₀ v0.le (h5 V hV).2 2) (sq_nonneg _) kp.le) (r0 n).le
    refine ⟨fun ε ε0 => (cl ε ε0).mono fun n h Λ hΛ => ⟨h Λ hΛ, ?_⟩, ?_⟩
    · unfold sinU
      simp only [obsU]
      have := site_sin (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m n) (rhoU (l n) (J n) (a n) Λ (w n) t fun p => -sphLap F p + c)
      rwa [sub_sub_cancel] at this
    · refine ⟨fun n => limUnder atTop (cosU (l n) (b n) (J n) (a n) (m n) (w n) t fun p => -sphLap F p + c), r2.mono fun n h => tendsto_nhds_limUnder h, Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
      filter_upwards [r2, cl (ε / 2) (half_pos ε0)] with n h1 h2
      have h := ((tendsto_nhds_limUnder h1).sub_const X).abs
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (le_of_tendsto h ?_) (half_lt_self ε0)
      filter_upwards [eventually_ge_atTop (cube (N n))] with Λ hΛ using (h2 Λ hΛ).le
  refine ⟨N, w, σ, size, ev.mono fun n h => h.1, σt, sone, squeeze_zero' (.of_forall fun n => tsum_nonneg (t0 n)) (by filter_upwards [one, sone] with n h1 h2 using h2.tsum_le_of_sum_le h1) et,
    fun r ε ε0 => lowInf_unif s U0 ev σt dt one1 r ε0, fun κ => ?_, ?_⟩
  · obtain ⟨M, Mt, -, law⟩ := light_mean.2 _ _ _ _ _ _ s1 κ
    have mt : ∀ θ : ℝ, Tendsto (fun n => M n + θ * √(lamL (l n) (J n))) atTop (𝓝 0) := fun θ => by simpa using Mt.add (rt.const_mul θ)
    obtain ⟨C, I⟩ := ir_unif
    obtain ⟨R, a₁, R0, a10, lip⟩ := mass_lip I
    have sm := fun θ : ℝ => (core (κ + θ) _ (mt θ) (law θ)).avg (fun y => y ^ 2) (by fun_prop) sq_growth
    have smW : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |sqU (l n) (b n) (J n) (a n) (M n + θ * √(lamL (l n) (J n))) (w n) Λ - meanL (κ + θ) fun y => y ^ 2| < ε := fun θ ε ε0 => by
      set ς := meanL (κ + θ) fun y => y ^ 2 with hς
      have ς0 : 0 < ς := by rw [hς, meanL_eq]; exact qav_pos I0 _
      -- `η` and `d`
      set η := min 1 (ε / (16 * (ς + 1))) with hη
      have η0 : 0 < η := lt_min one_pos (by positivity)
      have η1 : η ≤ 1 := min_le_left _ _
      have η2 : η * (ς + 1) ≤ ε / 16 := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (le_of_eq ?_)
        field_simp
      have hS := (law θ (fun y => y ^ 2) (by fun_prop) sq_growth).eventually_le_const (lt_add_one _)
      set d := min 1 (ε / 16) / (1 + 1 / η) with hd
      have i0 : 0 < 1 + 1 / η := by positivity
      have d0 : 0 < d := div_pos (lt_min one_pos (by positivity)) i0
      have dd : (1 + 1 / η) * d = min 1 (ε / 16) := by rw [hd]; field_simp
      filter_upwards [sm θ (min 1 (ε / 4)) (lt_min one_pos (by positivity)), close_seq s1 B1 U0 wU dt one1 (mt θ) hS d0] with n h1 h2 Λ hΛ
      have k1 := h1 Λ hΛ; have k2 := h2 Λ hΛ
      set m := M n + θ * √(lamL (l n) (J n)) with hm
      change |sqL (l n) (b n) (J n) (a n) m Λ - ς| < _ at k1
      have g0 : 0 ≤ √(lamL (l n) (J n)) / volL (a n) Λ ^ 2 := by positivity
      have e1 := sqL_SV (l n) (b n) (J n) (a n) (2 - m) (hl n) (J0 n) (a0 n) Λ
      have e2 := sqU_QM (b := b n) (A := 2 - m) (hl n) (J0 n) (a0 n) (w n) Λ
      rw [sub_sub_cancel] at e1 e2
      have p1 := mul_le_mul_of_nonneg_left (site_twoE (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m) (fun _ => 1) (fun x => w n x - 1) η0) g0
      have p2 := mul_le_mul_of_nonneg_left (site_twoE (b := b n) (hl n) (J0 n) (a0 n) Λ (2 - m) (w n) (fun x => -1 * (w n x - 1)) η0) g0
      have f1 : (fun x => (1:ℝ) + (w n x - 1)) = w n := by ext x; ring
      have f2 : (fun x => w n x + -1 * (w n x - 1)) = fun _ => 1 := by ext x; ring
      rw [f1] at p1
      rw [f2, QM_smul (hl n) (J0 n) (a0 n)] at p2
      change _ ≤ _ * ((1 + η) * SV (l n) (b n) (J n) (a n) (2 - m) Λ + _) at p1
      change _ * SV (l n) (b n) (J n) (a n) (2 - m) Λ ≤ _ at p2
      set g := √(lamL (l n) (J n)) / volL (a n) Λ ^ 2
      set S := SV (l n) (b n) (J n) (a n) (2 - m) Λ
      set Q := QM (l n) (b n) (J n) (a n) (w n) (2 - m) Λ
      set q := QM (l n) (b n) (J n) (a n) (fun x => w n x - 1) (2 - m) Λ
      have k3 : (1 + 1 / η) * (g * q) ≤ min 1 (ε / 16) := dd ▸ mul_le_mul_of_nonneg_left k2 i0.le
      have j1 := min_le_left 1 (ε / 16); have j2 := min_le_right 1 (ε / 16)
      have j3 := min_le_left 1 (ε / 4); have j4 := min_le_right 1 (ε / 4)
      rw [e1] at k1
      rw [e2]
      have k4 := abs_lt.1 k1
      have p1' : g * Q ≤ g * S + η * (g * S) + (1 + 1 / η) * (g * q) := by linarith
      have p2' : g * S ≤ g * Q + η * (g * Q) + (1 + 1 / η) * (g * q) := by linarith
      have S1 : g * S ≤ ς + 1 := by linarith
      have S2 := mul_le_mul_of_nonneg_left S1 η0.le
      have Q1 : g * Q ≤ 3 * (ς + 1) := by
        have := mul_le_mul_of_nonneg_right η1 (by linarith : 0 ≤ ς + 1)
        linarith
      have Q2 := mul_le_mul_of_nonneg_left Q1 η0.le
      rw [abs_lt]
      constructor <;> linarith
    obtain ⟨m, ex, near⟩ := exact_coreW (b := b) (N := N) hl J0 a0 s.lim (fun θ => (mt θ).eventually_le_const two_pos) (by
      filter_upwards [s.lim.eventually_le_const a10, (mt (-1)).eventually_const_le (by norm_num : (-1:ℝ) < 0)] with n h1 h2
      exact ⟨R, 3, R0, by linarith, fun V A0 h h3 => lip V (hl n) (s.crit n) (a0 n) h1 A0 h h3⟩) sm (ev.mono fun n h x => ⟨h.1.nonneg x, (le_abs_self _).trans (h.2 x)⟩) smW
    obtain ⟨m0, h⟩ := near_seq s1 rt Mt law near
    refine ⟨m, m0, ex, lawU κ m m0 ?_⟩
    simpa only [zero_mul, add_zero] using (h 0).2
  · obtain ⟨M, Mt, -, law⟩ := light_mean.2 _ _ _ _ _ _ s1 0
    have e1 : ∀ (κ : ℝ) n, (M n / √(lamL (l n) (J n)) + κ) * √(lamL (l n) (J n)) = M n + κ * √(lamL (l n) (J n)) := fun κ n => by have := r0 n; field_simp
    refine ⟨fun n => M n / √(lamL (l n) (J n)), Mt.congr fun n => (div_mul_cancel₀ _ (r0 n).ne').symm, fun κ => ?_⟩
    simp only [e1]
    refine lawU κ _ (by simpa using Mt.add (rt.const_mul κ)) ?_
    have := law κ
    rwa [zero_add] at this

end FlatTriviality
