import FixedCoupling.RgFlDef
/-!
# Package F7: where the flow stops

* `flB_stop`: there is a scale `J` with `½ L⁻² η ≤ g_J Λ₀² ≤ η`, `1/Λ₀ = s L^J`. (The lower end `L⁻² η` of the text can be missed.)
* `flB_stop_torus`: the same with the hypotheses in terms of the side `P = s L^N` of the torus; `J + 2 ≤ N`.
* `flB_stop_asym`: `ĝ log(1/s) → log L / β`, for the reference coupling, `flB_stop_asym'` for any coupling that differs by `O(g²(1+|log g|))`.
  The hypothesis on the couplings is the conclusion of `crit_asy`.
* `flB_size`: the hypothesis of prop:flow on the size of the lump at the last scale, with `B' = 2 L² C / η`.
-/
open Finset Filter Topology
namespace Rg

/-- The scale where the flow stops. Below any scale `M` where the quotient is `≤ η`. -/
theorem flB_stop {L : ℕ} (hL : 2 ≤ L) {g : ℕ → ℝ} {s η : ℝ} {M : ℕ} (_hη : 0 < η)
    (hr : ∀ j < M, g j / 2 ≤ g (j + 1)) (h0 : η < g 0 / s ^ 2) (hM : g M / (s * (L : ℝ) ^ M) ^ 2 ≤ η) :
    ∃ J ≤ M, 0 < J ∧ g J / (s * (L : ℝ) ^ J) ^ 2 ≤ η ∧ η / (2 * (L : ℝ) ^ 2) ≤ g J / (s * (L : ℝ) ^ J) ^ 2 := by
  classical
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hex : ∃ J, J ≤ M ∧ g J / (s * (L : ℝ) ^ J) ^ 2 ≤ η := ⟨M, le_rfl, hM⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  set J := Nat.find hex
  have hJ : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h] at h2; simp at h2; linarith
    · exact h
  refine ⟨J, h1, hJ, h2, ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
  have h3 : η < g i / (s * (L : ℝ) ^ i) ^ 2 := by
    have := hmin i (by omega); push Not at this; exact this (by omega)
  have h4 := hr i (by omega)
  rw [hi]
  have e : g (i + 1) / (s * (L : ℝ) ^ (i + 1)) ^ 2 = g (i + 1) / (s * (L : ℝ) ^ i) ^ 2 / (L : ℝ) ^ 2 := by
    rw [div_div]; congr 1; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : g i / (s * (L : ℝ) ^ i) ^ 2 / 2 ≤ g (i + 1) / (s * (L : ℝ) ^ i) ^ 2 := by
    rw [div_right_comm]; gcongr
  have h6 : η ≤ 2 * (g (i + 1) / (s * (L : ℝ) ^ i) ^ 2) := by linarith
  calc η * (L : ℝ) ^ 2 ≤ 2 * (g (i + 1) / (s * (L : ℝ) ^ i) ^ 2) * (L : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

/-- The stop on a torus of side `s L^N`: it is enough that the spacing is small and the side is large. -/
theorem flB_stop_torus {L N : ℕ} (hL : 2 ≤ L) (hN : 2 ≤ N) {g : ℕ → ℝ} {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (hg : ∀ j ≤ N - 2, 0 < g j)
    (hr : ∀ j < N - 2, g j / 2 ≤ g (j + 1) ∧ g (j + 1) ≤ g j) (h0 : η * s ^ 2 < g 0) (hP : g 0 * (L : ℝ) ^ 4 ≤ η * (s * (L : ℝ) ^ N) ^ 2) :
    ∃ J, 0 < J ∧ J + 2 ≤ N ∧ g J / (s * (L : ℝ) ^ J) ^ 2 ≤ η ∧ η / (2 * (L : ℝ) ^ 2) ≤ g J / (s * (L : ℝ) ^ J) ^ 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have mono : ∀ j ≤ N - 2, g j ≤ g 0 := fun j => by
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro h; exact ((hr j (by omega)).2).trans (ih (by omega))
  obtain ⟨J, h1, h2, h3, h4⟩ := flB_stop hL (M := N - 2) (s := s) hη (fun j hj => (hr j hj).1) (by rwa [lt_div_iff₀ (by positivity)]) (by
    rw [div_le_iff₀ (by positivity)]
    refine (mono _ le_rfl).trans ?_
    have e : (s * (L : ℝ) ^ N) ^ 2 = (s * (L : ℝ) ^ (N - 2)) ^ 2 * (L : ℝ) ^ 4 := by
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    rw [e, ← mul_assoc] at hP
    exact le_of_mul_le_mul_right hP (by positivity))
  exact ⟨J, h2, by omega, h3, h4⟩

/-- The window in terms of the block side `s L^J = 1/Λ₀`. -/
theorem flB_window {L J : ℕ} (hL : 2 ≤ L) {g s η : ℝ} (hs : 0 < s) (hη : 0 < η) (h1 : g / (s * (L : ℝ) ^ J) ^ 2 ≤ η)
    (h2 : η / (2 * (L : ℝ) ^ 2) ≤ g / (s * (L : ℝ) ^ J) ^ 2) :
    g / η ≤ (s * (L : ℝ) ^ J) ^ 2 ∧ (s * (L : ℝ) ^ J) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / η * g := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  constructor
  · rw [div_le_iff₀ (by positivity)] at h1 ⊢; linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith

/-- **The size of the lump at the last scale**, the hypothesis `e_J ω ≤ B' g_J` of prop:flow, with `B' = 2 L² C / η`. `ω ≤ C s²/p` is the size of the
lump in lattice units, `p = 1/z_*`. -/
theorem flB_size {L J : ℕ} (hL : 2 ≤ L) {g s η p C w : ℝ} (hs : 0 < s) (hη : 0 < η) (hp : 0 < p) (hC : 0 ≤ C)
    (h1 : g / (s * (L : ℝ) ^ J) ^ 2 ≤ η) (h2 : η / (2 * (L : ℝ) ^ 2) ≤ g / (s * (L : ℝ) ^ J) ^ 2) (hw : w ≤ C * (s ^ 2 * p⁻¹)) :
    p * (L : ℝ) ^ (2 * J) * w ≤ 2 * (L : ℝ) ^ 2 * C / η * g := by
  calc _ ≤ p * (L : ℝ) ^ (2 * J) * (C * (s ^ 2 * p⁻¹)) := by gcongr
    _ = C * (s * (L : ℝ) ^ J) ^ 2 := by field_simp; ring
    _ ≤ C * (2 * (L : ℝ) ^ 2 / η * g) := by gcongr; exact (flB_window hL hs hη h1 h2).2
    _ = _ := by ring

section asym
variable {ι : Type*} {l : Filter ι} {L : ℕ} {β lam η : ℝ} {T : ℝ → ℝ} {s g : ι → ℝ} {J : ι → ℕ}

/-- The stopping scale goes to infinity. -/
theorem flB_stop_J (hL : 2 ≤ L) (hη : 0 < η) (hs : Tendsto s l (𝓝[>] 0)) (hg : ∀ᶠ i in l, 0 < g i)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, |1 / g i - 1 / lam - β * J i| ≤ ε * J i + T ε)
    (h1 : ∀ᶠ i in l, g i / (s i * (L : ℝ) ^ J i) ^ 2 ≤ η) : Tendsto J l atTop := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine tendsto_atTop.2 fun b => ?_
  set F : ℕ → ℝ := fun j => η * ((L : ℝ) ^ j) ^ 2 * (1 / lam + β * j + (1 * j + T 1)) with hF
  have h0 : Tendsto (fun i => ((s i) ^ 2)⁻¹) l atTop := by
    refine Tendsto.comp tendsto_inv_nhdsGT_zero ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (tendsto_nhdsWithin_iff.1 hs).1.pow 2; simpa using this
    · filter_upwards [(tendsto_nhdsWithin_iff.1 hs).2] with i hi
      have : (0 : ℝ) < s i := hi
      exact pow_pos this 2
  filter_upwards [h0.eventually_gt_atTop (∑ j ∈ range b, |F j|), hg, ha 1 one_pos, h1, (tendsto_nhdsWithin_iff.1 hs).2] with i h2 h3 h4 h5 h6
  by_contra hb
  push Not at hb
  have s0 : (0 : ℝ) < s i := h6
  have h7 : (s i ^ 2)⁻¹ ≤ F (J i) := by
    rw [div_le_iff₀ (by positivity)] at h5
    have h8 : 1 / g i ≤ 1 / lam + β * J i + (1 * J i + T 1) := by linarith [(abs_le.1 h4).2]
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    have h9 : g i * (1 / g i) = 1 := by field_simp
    have hp : 0 < 1 / g i := by positivity
    calc (1 : ℝ) = g i * (1 / g i) := h9.symm
      _ ≤ (η * (s i * (L : ℝ) ^ J i) ^ 2) * (1 / g i) := by gcongr
      _ ≤ (η * (s i * (L : ℝ) ^ J i) ^ 2) * (1 / lam + β * J i + (1 * J i + T 1)) := by gcongr
      _ = _ := by simp only [hF]; ring
  have h8 : F (J i) ≤ ∑ j ∈ range b, |F j| := (le_abs_self _).trans
    (single_le_sum (f := fun j => |F j|) (fun _ _ => abs_nonneg _) (mem_range.2 hb))
  linarith

/-- `J g_J → 1/β`. -/
theorem flB_stop_Jg (hβ : 0 < β) (hg : ∀ᶠ i in l, 0 < g i) (hJ : Tendsto J l atTop)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, |1 / g i - 1 / lam - β * J i| ≤ ε * J i + T ε) :
    Tendsto (fun i => (J i : ℝ) * g i) l (𝓝 (1 / β)) := by
  have hJ' : Tendsto (fun i => (J i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hJ
  have key : Tendsto (fun i => 1 / g i / J i) l (𝓝 β) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [ha (ε / 2) (by positivity), hJ'.eventually_gt_atTop (max 1 ((|T (ε / 2)| + |1 / lam|) / (ε / 4)))] with i h1 h2
    have j1 : (1 : ℝ) < J i := (le_max_left _ _).trans_lt h2
    have j2 := (le_max_right _ _).trans_lt h2
    rw [div_lt_iff₀ (by positivity)] at j2
    have j0 : (0 : ℝ) < J i := by linarith
    rw [Real.dist_eq]
    have e : 1 / g i / J i - β = (1 / g i - β * J i) / J i := by field_simp
    rw [e, abs_div, abs_of_pos j0, div_lt_iff₀ j0]
    have h3 : |1 / g i - β * J i| ≤ |1 / g i - 1 / lam - β * J i| + |1 / lam| := by
      have := abs_add_le (1 / g i - 1 / lam - β * J i) (1 / lam)
      rwa [show 1 / g i - 1 / lam - β * J i + 1 / lam = 1 / g i - β * J i by ring] at this
    have := le_abs_self (T (ε / 2))
    nlinarith
  have := key.inv₀ hβ.ne'
  rw [one_div]
  refine this.congr' ?_
  filter_upwards [hg] with i hi
  rw [one_div, div_eq_mul_inv, mul_inv, inv_inv, inv_inv, mul_comm]

/-- **`ĝ log(1/s) → log L / β`** at the stopping scale. -/
theorem flB_stop_asym (hL : 2 ≤ L) (hβ : 0 < β) (hη : 0 < η) (hs : Tendsto s l (𝓝[>] 0)) (hg : ∀ᶠ i in l, 0 < g i)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, |1 / g i - 1 / lam - β * J i| ≤ ε * J i + T ε)
    (h1 : ∀ᶠ i in l, g i / (s i * (L : ℝ) ^ J i) ^ 2 ≤ η) (h2 : ∀ᶠ i in l, η / (2 * (L : ℝ) ^ 2) ≤ g i / (s i * (L : ℝ) ^ J i) ^ 2) :
    Tendsto (fun i => g i * Real.log (1 / s i)) l (𝓝 (Real.log L / β)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hJ := flB_stop_J hL hη hs hg ha h1
  have hJ' : Tendsto (fun i => (J i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hJ
  have hJg := flB_stop_Jg hβ hg hJ ha
  have b0 : (1 / β) ≠ 0 := by positivity
  have hlJ : Tendsto (fun i => Real.log (J i) / J i) l (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hJ'
  have hinv : Tendsto (fun i => (J i : ℝ)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hJ'
  have hlg : Tendsto (fun i => Real.log (g i) / J i) l (𝓝 0) := by
    have := ((hJg.log b0).mul hinv).sub hlJ
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hg, hJ'.eventually_gt_atTop 0] with i hi hj
    rw [Real.log_mul hj.ne' hi.ne']; field_simp; ring
  -- the block side
  have hw : Tendsto (fun i => Real.log ((s i * (L : ℝ) ^ J i) ^ 2) / J i) l (𝓝 0) := by
    have lo : Tendsto (fun i => Real.log (g i) / J i + Real.log (1 / η) * (J i : ℝ)⁻¹) l (𝓝 0) := by
      simpa using hlg.add (hinv.const_mul (Real.log (1 / η)))
    have hi : Tendsto (fun i => Real.log (g i) / J i + Real.log (2 * (L : ℝ) ^ 2 / η) * (J i : ℝ)⁻¹) l (𝓝 0) := by
      simpa using hlg.add (hinv.const_mul (Real.log (2 * (L : ℝ) ^ 2 / η)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    all_goals
      filter_upwards [hg, hJ'.eventually_gt_atTop 0, h1, h2, (tendsto_nhdsWithin_iff.1 hs).2] with i g0 j0 a1 a2 s0
      have s0 : (0 : ℝ) < s i := s0
      obtain ⟨w1, w2⟩ := flB_window hL s0 hη a1 a2
      rw [← div_eq_mul_inv, ← add_div]
      gcongr
    · rw [← Real.log_mul g0.ne' (by positivity)]
      exact Real.log_le_log (by positivity) (by rwa [mul_one_div])
    · rw [← Real.log_mul g0.ne' (by positivity)]
      exact Real.log_le_log (by positivity) (by rw [mul_comm (g i)]; exact w2)
  have hls : Tendsto (fun i => Real.log (1 / s i) / J i) l (𝓝 (Real.log L)) := by
    have := (hw.const_mul (-(1 / 2 : ℝ))).const_add (Real.log L)
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hJ'.eventually_gt_atTop 0, (tendsto_nhdsWithin_iff.1 hs).2] with i j0 s0
    have s0 : (0 : ℝ) < s i := s0
    rw [Real.log_pow, Real.log_mul s0.ne' (by positivity), Real.log_pow, one_div (s i), Real.log_inv]
    push_cast; field_simp; ring
  have := hJg.mul hls
  rw [one_div_mul_eq_div] at this
  refine this.congr' ?_
  filter_upwards [hJ'.eventually_gt_atTop 0] with i j0
  field_simp

/-- The same for the ACTUAL coupling. -/
theorem flB_stop_asym' (hL : 2 ≤ L) (hβ : 0 < β) (hη : 0 < η) (hs : Tendsto s l (𝓝[>] 0)) (hg : ∀ᶠ i in l, 0 < g i)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, |1 / g i - 1 / lam - β * J i| ≤ ε * J i + T ε)
    (h1 : ∀ᶠ i in l, g i / (s i * (L : ℝ) ^ J i) ^ 2 ≤ η) (h2 : ∀ᶠ i in l, η / (2 * (L : ℝ) ^ 2) ≤ g i / (s i * (L : ℝ) ^ J i) ^ 2)
    {G : ι → ℝ} {C : ℝ} (hG : ∀ᶠ i in l, |G i - g i| ≤ C * g i ^ 2 * (1 + |Real.log (g i)|)) :
    Tendsto g l (𝓝 0) ∧ Tendsto (fun i => G i * Real.log (1 / s i)) l (𝓝 (Real.log L / β)) := by
  have A := flB_stop_asym hL hβ hη hs hg ha h1 h2
  have hJ' : Tendsto (fun i => (J i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp (flB_stop_J hL hη hs hg ha h1)
  have hJg := flB_stop_Jg hβ hg (flB_stop_J hL hη hs hg ha h1) ha
  have g0 : Tendsto g l (𝓝 0) := by
    have := hJg.mul (tendsto_inv_atTop_zero.comp hJ')
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hJ'.eventually_gt_atTop 0] with i j0
    simp only [Function.comp]; field_simp
  refine ⟨g0, ?_⟩
  have g0' : Tendsto g l (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨g0, hg⟩
  have H0 : Tendsto (fun x : ℝ => Real.log x * x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have B : Tendsto (fun i => C * (g i + |Real.log (g i) * g i|)) l (𝓝 0) := by
    have h := (H0.comp g0').abs
    have := (g0.add h).const_mul C
    simpa using this
  have D : Tendsto (fun i => (G i - g i) / g i) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ B
    filter_upwards [hG, hg] with i h3 h4
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h4, div_le_iff₀ h4]
    refine h3.trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos h4]; ring
  have := A.add (D.mul A)
  rw [zero_mul, add_zero] at this
  refine this.congr' ?_
  filter_upwards [hg] with i h4
  field_simp; ring
end asym
end Rg
