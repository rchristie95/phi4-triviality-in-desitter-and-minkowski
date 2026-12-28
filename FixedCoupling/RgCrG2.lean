import FixedCoupling.RgCrG1
import FixedCoupling.RgFlB1
/-!
# Package C7, second half: consequences

* `crG_act`: the growth of the inverse of the ACTUAL coupling `g_j = (V j).1`, with an additional error `|log lam|`.
* `crG_stop_lim`: along any family of critical flows with spacing `s → 0` and stopping scales `J`: `J → ∞`, `ḡ_J → 0` and
  `ḡ_J log(1/s), g_J log(1/s) → log L / β' = 8π²/9`.
* `crG_stop`: the same with `ε`, uniform in the torus, in `σ`, `m²` and in the flow.
* `crG_F7`: all this for the constants of prop:step, with the existence of the stopping scale.
-/
open Finset Filter Topology
set_option linter.unusedVariables false
namespace Rg

/-- `log L / β' = 8π²/9`, for every `L`. -/
theorem crG_bt {L : ℕ} (hL : 2 ≤ L) : 0 < crit_bt L ∧ Real.log L / crit_bt L = 8 * Real.pi ^ 2 / 9 := by
  have h : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hp := Real.pi_pos
  refine ⟨by unfold crit_bt; positivity, ?_⟩
  unfold crit_bt; field_simp

/-- `x |log x| ≤ 2 √x`. -/
theorem crG_xlog {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) : x * |Real.log x| ≤ 2 * √x := by
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have h := (Real.abs_log_mul_self_lt (√x) hs (Real.sqrt_le_one.2 h1)).le
  rw [Real.log_sqrt hx.le, abs_mul, abs_of_pos hs, abs_div, abs_two] at h
  calc x * |Real.log x| = 2 * √x * (|Real.log x| / 2 * √x) := by nlinarith [Real.mul_self_sqrt hx.le]
    _ ≤ 2 * √x * 1 := by gcongr
    _ = _ := mul_one _

section
variable {Nc L N : ℕ} [NeZero L] {q : st_Prm} {Cp CR C lam σ m2 : ℝ} {gb : ℕ → ℝ} {V : ℕ → ℝ × ℝ × ℝ} {K : ∀ j, st_Act L N j}

/-- All reference couplings are at most `2 lam`. -/
theorem crG_le (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (hl : 0 < lam) (hs : 2 * C * lam ≤ 1) {j : ℕ} (hj : j < N) : gb j ≤ 2 * lam := by
  have := (h.near 0 j (by omega)).1
  rw [Nat.zero_add] at this
  exact this.trans (h.g0 (by omega) hl hs)

/-- The actual coupling is positive, comparable with `ḡ`, and the inverses differ by `O(|log ḡ|)`. -/
theorem crG_near (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (hC : 0 < C) (hl : 0 < lam) (hs : 2 * C * lam ≤ 1) (hs1 : 2 * lam ≤ 1)
    (hs2 : 32 * C ^ 2 * lam ≤ 1) {j : ℕ} (hj : j < N) :
    gb j / 2 ≤ (V j).1 ∧ |1 / (V j).1 - 1 / gb j| ≤ 2 * C * |Real.log (gb j)| := by
  have p := h.pos j hj
  have hg := crG_le h hl hs hj
  have a := h.g_near j hj
  have b := crG_xlog p (hg.trans hs1)
  have c : 4 * C * √(gb j) ≤ 1 := by
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    rw [mul_pow, Real.sq_sqrt p.le]
    nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 16 * C ^ 2)]
  have d : C * (gb j ^ 2 * |Real.log (gb j)|) ≤ gb j / 2 := by
    calc C * (gb j ^ 2 * |Real.log (gb j)|) = C * gb j * (gb j * |Real.log (gb j)|) := by ring
      _ ≤ C * gb j * (2 * √(gb j)) := by gcongr
      _ = gb j / 2 * (4 * C * √(gb j)) := by ring
      _ ≤ gb j / 2 * 1 := by gcongr
      _ = _ := mul_one _
  have a1 := abs_le.1 a
  have e : gb j / 2 ≤ (V j).1 := by linarith [a1.1]
  have pV : 0 < (V j).1 := by linarith
  refine ⟨e, ?_⟩
  have f : 1 / (V j).1 - 1 / gb j = -(((V j).1 - gb j) / ((V j).1 * gb j)) := by field_simp; ring
  rw [f, abs_neg, abs_div, abs_of_pos (mul_pos pV p), div_le_iff₀ (mul_pos pV p)]
  refine a.trans ?_
  calc C * (gb j ^ 2 * |Real.log (gb j)|) = 2 * C * |Real.log (gb j)| * (gb j / 2 * gb j) := by ring
    _ ≤ _ := by gcongr

/-- `|log ḡ_j| ≤ |log lam| + log (1 + lam j) + O(1)`. -/
theorem crG_logg (h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K) (hC : 0 < C) (hl : 0 < lam) (hs : 2 * C * lam ≤ 1) (hs1 : 2 * lam ≤ 1)
    {j : ℕ} (hj : j < N) : |Real.log (gb j)| ≤ |Real.log lam| + Real.log (2 + C) + Real.log (1 + lam * j) := by
  have p := h.pos j hj
  have x0 : 0 ≤ lam * j := by positivity
  rw [abs_of_nonpos (Real.log_nonpos p.le ((crG_le h hl hs hj).trans hs1)), abs_of_nonpos (Real.log_nonpos hl.le (by linarith)), ← Real.log_inv,
    ← Real.log_inv, ← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have a := (h.asy j hj).2
  have e : lam⁻¹ * (2 + C) * (1 + lam * j) = 1 / lam + (1 + C) / lam + (2 + C) * j := by field_simp; ring
  have b : C ≤ (1 + C) / lam := by rw [le_div_iff₀ hl]; nlinarith
  rw [e, inv_eq_one_div]
  have : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  nlinarith
end

/-- **The growth of the inverse of the actual coupling.** -/
theorem crG_act {Nc L : ℕ} (hNc : 4 ≤ Nc) (hL : 81 ≤ L) [NeZero L] {C : ℝ} (hC : 0 < C) : ∃ T : ℝ, 0 < T ∧
    ∀ (q : st_Prm) (Cp CR lam : ℝ), 0 < lam → 2 * C * lam ≤ 1 → 2 * lam ≤ 1 → 32 * C ^ 2 * lam ≤ 1 → ∀ (N : ℕ) (σ m2 : ℝ),
    (L : ℝ)⁻¹ < σ → σ ≤ 1 → 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ →
    ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → ∀ j < N,
      0 < (V j).1 ∧ |1 / (V j).1 - 1 / lam - crit_bt L * j| ≤ T * (1 + |Real.log lam| + Real.log (1 + lam * j)) := by
  obtain ⟨T, hT, H⟩ := crG_core hNc hL hC
  have l2 : 0 ≤ Real.log (2 + C) := Real.log_nonneg (by linarith)
  refine ⟨T + 2 * C + 2 * C * Real.log (2 + C), by positivity, fun q Cp CR lam hl s1 s2 s3 N σ m2 h1 h2 h3 h4 gb V K h j hj => ?_⟩
  obtain ⟨n1, n2⟩ := crG_near h hC hl s1 s2 s3 hj
  have p := h.pos j hj
  have a := H q Cp CR lam hl s1 N σ m2 h1 h2 h3 h4 gb V K h j hj
  have b := crG_logg h hC hl s1 s2 hj
  have x0 : 0 ≤ lam * j := by positivity
  have hl0 : 0 ≤ Real.log (1 + lam * j) := Real.log_nonneg (by linarith)
  have hl1 := abs_nonneg (Real.log lam)
  refine ⟨by linarith, ?_⟩
  have t := abs_add_le (1 / (V j).1 - 1 / gb j) (1 / gb j - 1 / lam - crit_bt L * j)
  rw [show 1 / (V j).1 - 1 / gb j + (1 / gb j - 1 / lam - crit_bt L * j) = 1 / (V j).1 - 1 / lam - crit_bt L * j by ring] at t
  have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2 * C)
  have k1 : 0 ≤ T * |Real.log lam| := by positivity
  have k2 : 0 ≤ 2 * C * Real.log (2 + C) * (|Real.log lam| + Real.log (1 + lam * j)) := by positivity
  nlinarith

/-- **`ḡ_J log(1/s) → log L/β'` along any family of critical flows** with fixed `lam`, spacing `s → 0` and stopping scale `J`; also for the actual
coupling. The torus, `σ`, `m²` and the flow may vary. -/
theorem crG_stop_lim {Nc L : ℕ} (hNc : 4 ≤ Nc) (hL : 81 ≤ L) [NeZero L] {q : st_Prm} {Cp CR C lam η : ℝ} (hC : 0 < C) (hl : 0 < lam)
    (hs : 2 * C * lam ≤ 1) (hs1 : lam ≤ 1) (hη : 0 < η) {ι : Type*} {l : Filter ι} {s σ m2 : ι → ℝ} {N J : ι → ℕ} {gb : ι → ℕ → ℝ} {V : ι → ℕ → ℝ × ℝ × ℝ}
    {K : ∀ i j, st_Act L (N i) j} (hs0 : Tendsto s l (𝓝[>] 0)) (hp : ∀ᶠ i in l, (L : ℝ)⁻¹ < σ i ∧ σ i ≤ 1 ∧ 0 ≤ m2 i ∧ m2 i ≤ ((L : ℝ) ^ (2 * N i))⁻¹)
    (h : ∀ᶠ i in l, crit_Good Nc L (N i) q Cp CR C lam (σ i) (m2 i) (gb i) (V i) (K i)) (hJ : ∀ᶠ i in l, J i < N i)
    (h1 : ∀ᶠ i in l, gb i (J i) / (s i * (L : ℝ) ^ J i) ^ 2 ≤ η)
    (h2 : ∀ᶠ i in l, η / (2 * (L : ℝ) ^ 2) ≤ gb i (J i) / (s i * (L : ℝ) ^ J i) ^ 2) :
    Tendsto J l atTop ∧ Tendsto (fun i => gb i (J i)) l (𝓝 0) ∧
      Tendsto (fun i => gb i (J i) * Real.log (1 / s i)) l (𝓝 (Real.log L / crit_bt L)) ∧
      Tendsto (fun i => (V i (J i)).1 * Real.log (1 / s i)) l (𝓝 (Real.log L / crit_bt L)) := by
  obtain ⟨T, hT, H⟩ := crG_core hNc hL hC
  have hL2 : 2 ≤ L := by omega
  have hb := (crG_bt hL2).1
  have hg : ∀ᶠ i in l, 0 < gb i (J i) := by filter_upwards [h, hJ] with i a b using a.pos _ b
  have ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, |1 / gb i (J i) - 1 / lam - crit_bt L * J i| ≤ ε * J i + T * (1 + (ε / T + |Real.log (ε / T)|)) := by
    intro ε hε
    filter_upwards [h, hJ, hp] with i a b c
    refine (H q Cp CR lam hl hs (N i) (σ i) (m2 i) c.1 c.2.1 c.2.2.1 c.2.2.2 _ _ _ a _ b).trans ?_
    have l1 : lam * J i ≤ J i := mul_le_of_le_one_left (Nat.cast_nonneg _) hs1
    have x0 : 0 ≤ lam * J i := by positivity
    have h2 : Real.log (1 + lam * J i) ≤ Real.log (1 + J i) := Real.log_le_log (by positivity) (by linarith)
    have h3 := h2.trans (crG_log (div_pos hε hT) (Nat.cast_nonneg (J i)))
    calc _ ≤ T * (1 + (ε / T * J i + (ε / T + |Real.log (ε / T)|))) := by gcongr
      _ = _ := by field_simp; ring
  have hG : ∀ᶠ i in l, |(V i (J i)).1 - gb i (J i)| ≤ C * gb i (J i) ^ 2 * (1 + |Real.log (gb i (J i))|) := by
    filter_upwards [h, hJ] with i a b
    refine (a.g_near _ b).trans ?_
    rw [← mul_assoc]; gcongr; linarith
  have A := flB_stop_asym' (g := fun i => gb i (J i)) (G := fun i => (V i (J i)).1) (T := fun ε => T * (1 + (ε / T + |Real.log (ε / T)|)))
    hL2 hb hη hs0 hg ha h1 h2 hG
  exact ⟨flB_stop_J (g := fun i => gb i (J i)) (T := fun ε => T * (1 + (ε / T + |Real.log (ε / T)|))) hL2 hη hs0 hg ha h1, A.1,
    flB_stop_asym (g := fun i => gb i (J i)) (T := fun ε => T * (1 + (ε / T + |Real.log (ε / T)|))) hL2 hb hη hs0 hg ha h1 h2, A.2⟩

/-- A critical flow with a spacing and a stopping scale. -/
structure crG_Dat (Nc L : ℕ) [NeZero L] (q : st_Prm) (Cp CR C lam η : ℝ) where
  (s σ m2 : ℝ)
  (N J : ℕ)
  (gb : ℕ → ℝ)
  (V : ℕ → ℝ × ℝ × ℝ)
  (K : ∀ j, st_Act L N j)
  hp : (L : ℝ)⁻¹ < σ ∧ σ ≤ 1 ∧ 0 ≤ m2 ∧ m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹
  h : crit_Good Nc L N q Cp CR C lam σ m2 gb V K
  hJ : J < N
  h1 : gb J / (s * (L : ℝ) ^ J) ^ 2 ≤ η
  h2 : η / (2 * (L : ℝ) ^ 2) ≤ gb J / (s * (L : ℝ) ^ J) ^ 2

/-- **Uniform form**: for a small spacing the products are close to `8π²/9`, whatever the torus and the flow. -/
theorem crG_stop {Nc L : ℕ} (hNc : 4 ≤ Nc) (hL : 81 ≤ L) [NeZero L] {q : st_Prm} {Cp CR C lam η ε : ℝ} (hC : 0 < C) (hl : 0 < lam)
    (hs : 2 * C * lam ≤ 1) (hs1 : lam ≤ 1) (hη : 0 < η) (hε : 0 < ε) (J₀ : ℕ) : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ (N : ℕ) (σ m2 : ℝ),
    (L : ℝ)⁻¹ < σ → σ ≤ 1 → 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → ∀ J < N,
      gb J / (s * (L : ℝ) ^ J) ^ 2 ≤ η → η / (2 * (L : ℝ) ^ 2) ≤ gb J / (s * (L : ℝ) ^ J) ^ 2 →
      J₀ ≤ J ∧ gb J ≤ ε ∧ |gb J * Real.log (1 / s) - 8 * Real.pi ^ 2 / 9| ≤ ε ∧ |(V J).1 * Real.log (1 / s) - 8 * Real.pi ^ 2 / 9| ≤ ε := by
  have A := crG_stop_lim (ι := crG_Dat Nc L q Cp CR C lam η) (l := comap (fun d => d.s) (𝓝[>] 0)) (s := fun d => d.s) (σ := fun d => d.σ)
    (m2 := fun d => d.m2) (N := fun d => d.N) (J := fun d => d.J) (gb := fun d => d.gb) (V := fun d => d.V) (K := fun d => d.K) hNc hL hC hl hs hs1 hη
    tendsto_comap (Eventually.of_forall fun d => d.hp) (Eventually.of_forall fun d => d.h) (Eventually.of_forall fun d => d.hJ)
    (Eventually.of_forall fun d => d.h1) (Eventually.of_forall fun d => d.h2)
  rw [(crG_bt (by omega : 2 ≤ L)).2] at A
  obtain ⟨A1, A2, A3, A4⟩ := A
  have E := (A1.eventually_ge_atTop J₀).and ((A2.eventually_le_const hε).and ((Metric.tendsto_nhds.1 A3 ε hε).and (Metric.tendsto_nhds.1 A4 ε hε)))
  rw [eventually_comap] at E
  obtain ⟨u, hu, H⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 E
  refine ⟨u, hu, fun s s0 s1 N σ m2 a1 a2 a3 a4 gb V K h J hJ h1 h2 => ?_⟩
  obtain ⟨x1, x2, x3, x4⟩ := H ⟨s0, s1⟩ (⟨s, σ, m2, N, J, gb, V, K, ⟨a1, a2, a3, a4⟩, h, hJ, h1, h2⟩ : crG_Dat Nc L q Cp CR C lam η) rfl
  rw [Real.dist_eq] at x3 x4
  exact ⟨x1, x2, x3.le, x4.le⟩

/-- **F7 for the critical flows**: `ls` does not depend on `η`, `ε`. For a small spacing `s` and a torus of side `s L^N ≥ (2 lam/η)^(1/2) L²` the stopping scale
exists, and at every scale in the window the running couplings times `log (1/s)` are within `ε` of `log L/β' = 8π²/9`. -/
theorem crG_F7 : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ C : ℝ, 0 < C → ∃ ls : ℝ, 0 < ls ∧ ∀ lam : ℝ, 0 < lam → lam ≤ ls →
    ∀ η ε : ℝ, 0 < η → 0 < ε → ∀ J₀ : ℕ, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ N : ℕ, 2 ≤ N → ∀ σ m2 : ℝ,
    (L : ℝ)⁻¹ < σ → σ ≤ 1 → 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ → ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K →
    (2 * lam * (L : ℝ) ^ 4 ≤ η * (s * (L : ℝ) ^ N) ^ 2 → ∃ J, 0 < J ∧ J + 2 ≤ N ∧ gb J / (s * (L : ℝ) ^ J) ^ 2 ≤ η ∧
      η / (2 * (L : ℝ) ^ 2) ≤ gb J / (s * (L : ℝ) ^ J) ^ 2) ∧
    ∀ J < N, gb J / (s * (L : ℝ) ^ J) ^ 2 ≤ η → η / (2 * (L : ℝ) ^ 2) ≤ gb J / (s * (L : ℝ) ^ J) ^ 2 →
      J₀ ≤ J ∧ gb J ≤ ε ∧ |gb J * Real.log (1 / s) - 8 * Real.pi ^ 2 / 9| ≤ ε ∧ |(V J).1 * Real.log (1 / s) - 8 * Real.pi ^ 2 / 9| ≤ ε := by
  refine fun P hP Nc hNc k₀ _ _ => ⟨1, one_pos, fun κ _ _ => ⟨81, fun L _ hL l₀ _ => ⟨1, le_rfl, fun Cp _ => ⟨1, one_pos, fun ρ _ _ =>
    ⟨1, one_pos, fun CL CR Cc _ _ _ Mc _ C hC => ⟨min (1 / (2 * C)) 1, by positivity, fun lam hl hls η ε hη hε J₀ => ?_⟩⟩⟩⟩⟩⟩
  have hs : 2 * C * lam ≤ 1 := by
    have := hls.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨u, hu, H⟩ := crG_stop (q := ⟨P, l₀, k₀, κ, ρ⟩) (Cp := Cp) (CR := CR) (by omega : 4 ≤ Nc) hL hC hl hs (hls.trans (min_le_right _ _)) hη hε J₀
  refine ⟨min u (√(lam / (4 * η))), by positivity, fun s s0 s1 N hN σ m2 a1 a2 a3 a4 gb V K h =>
    ⟨fun hP => ?_, H s s0 (s1.trans (min_le_left _ _)) N σ m2 a1 a2 a3 a4 gb V K h⟩⟩
  obtain ⟨g1, g2, -⟩ := crG_g0 h (by omega) hl hs
  refine flB_stop_torus (by omega) hN s0 hη (fun j hj => h.pos j (by omega)) (fun j hj => h.ratio j (by omega)) ?_ (le_trans (by gcongr) hP)
  have b : s ^ 2 ≤ lam / (4 * η) := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ lam / (4 * η))]
    exact pow_le_pow_left₀ s0.le (s1.trans (min_le_right _ _)) 2
  rw [le_div_iff₀ (by positivity)] at b
  linarith

/-- The growth of the actual coupling, for the constants of prop:step. -/
theorem crG_act_log : fl_Pre2 fun Nc L _ q Cp CL CR Cc Mc => ∀ C : ℝ, 0 < C → ∃ ls T : ℝ, 0 < ls ∧ 0 < T ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ ls → ∀ N : ℕ, 2 ≤ N → ∀ σ m2 : ℝ, (L : ℝ)⁻¹ < σ → σ ≤ 1 → 0 ≤ m2 → m2 ≤ ((L : ℝ) ^ (2 * N))⁻¹ →
    ∀ gb V K, crit_Good Nc L N q Cp CR C lam σ m2 gb V K → ∀ j < N,
      0 < (V j).1 ∧ |1 / (V j).1 - 1 / lam - crit_bt L * j| ≤ T * (1 + |Real.log lam| + Real.log (1 + lam * j)) := by
  refine fun P hP Nc hNc k₀ _ _ => ⟨1, one_pos, fun κ _ _ => ⟨81, fun L _ hL l₀ _ => ⟨1, le_rfl, fun Cp _ => ⟨1, one_pos, fun ρ _ _ =>
    ⟨1, one_pos, fun CL CR Cc _ _ _ Mc _ C hC => ?_⟩⟩⟩⟩⟩
  obtain ⟨T, hT, H⟩ := crG_act (by omega : 4 ≤ Nc) hL hC
  refine ⟨min (1 / (2 * C)) (min (1 / 2) (1 / (32 * C ^ 2))), T, by positivity, hT, fun lam hl hs N _ σ m2 => H _ Cp CR lam hl ?_ ?_ ?_ N σ m2⟩
  · have := hs.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  · linarith [hs.trans ((min_le_right _ _).trans (min_le_left _ _))]
  · have := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
end Rg
