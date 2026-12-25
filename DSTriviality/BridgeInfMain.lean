module

public import DSTriviality.BridgeInfModes

/-!
# The average and the other modes, in all regions that contain a large cube
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open DSTriviality.S4 (W W_pos)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- The function against which `χ` is integrated in `sY + ψ(f)`. -/
noncomputable def rhoL (l J a : ℝ) (V : Finset Site) (u : Site → ℝ) (s : ℝ) (f : S4 → ℝ) (x : Site) : ℝ :=
  s * (√√(lamL l J) / volL a V) + f (stereo fun i => a * x i) - (∑ z ∈ V, vS a z * (f (stereo fun i => a * z i) * u z)) / volL a V * u x

lemma obs (l J a : ℝ) (V : Finset Site) (u : Site → ℝ) (s : ℝ) (f : S4 → ℝ) (φ : Site → ℝ) :
    s * avgL l J a V φ + psiL J a V u f φ = Lf J a V (rhoL l J a V u s f) φ := by
  rw [avgL_Lf]
  unfold psiL ampL rhoL Lf
  have e : ∑ x ∈ V, vS a x * (f (stereo fun i => a * x i) * (chiL J a φ x - (∑ z ∈ V, vS a z * (u z * chiL J a φ z)) / volL a V * u x))
      = ∑ x ∈ V, vS a x * (f (stereo fun i => a * x i) * chiL J a φ x) - ∑ x ∈ V, vS a x * ((∑ z ∈ V, vS a z * (f (stereo fun i => a * z i) * u z)) / volL a V * u x * chiL J a φ x) := by
    have k : ∑ x ∈ V, vS a x * ((∑ z ∈ V, vS a z * (f (stereo fun i => a * z i) * u z)) / volL a V * u x * chiL J a φ x) = ∑ x ∈ V, vS a x * (f (stereo fun i => a * x i) * ((∑ z ∈ V, vS a z * (u z * chiL J a φ z)) / volL a V * u x)) := by
      have e1 : ∀ p q : ℝ, ∑ x ∈ V, vS a x * (p / volL a V * u x * chiL J a φ x) = p / volL a V * ∑ x ∈ V, vS a x * (u x * chiL J a φ x) := fun p q => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have e2 : ∀ p : ℝ, ∑ x ∈ V, vS a x * (f (stereo fun i => a * x i) * (p / volL a V * u x)) = p / volL a V * ∑ x ∈ V, vS a x * (f (stereo fun i => a * x i) * u x) := fun p => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e1 _ 0, e2]; ring
    rw [k, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **One cube and one larger region**, for the average and the other modes. -/
theorem cube_core {l b J a A C R Q G : ℝ} {N : ℕ} {Λ : Finset Site} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (l1 : lamL l J ≤ 1) (N1 : 1 ≤ N) (sub : cube N ⊆ Λ) (H : Fk l b J a A N Λ C R Q) (C0 : 0 < C) (R0 : 0 < R)
    {u : Site → ℝ} {U : ℝ} (U0 : 0 ≤ U) (hu : ∀ x, |u x| ≤ U) (out : ∀ x ∉ cube N, u x = 0) {f : S4 → ℝ} {D : ℝ} (D0 : 0 ≤ D) (hf : ∀ p, |f p| ≤ D) (t : ℝ) {q C2 : ℝ}
    (hq : q = |t| * (2 / I4) + D + D * U * (U * (I4 + 1) * (2 / I4))) (hC2 : C2 = |t| * (2 / I4) ^ 2 + D * U * U * (I4 + 1) * (2 / I4) ^ 2)
    (hG : gibbsK (phiSpin l b) (siteK J a (2 - A)) (cube N) (fun φ => Real.exp (q * Lf J a (cube N) (fun _ => 1) φ)) ≤ G) (sm : q ^ 2 * C * (1 / (lamL l J * (a ^ 2 * N))) ≤ 1) {δ : ℝ} (δ0 : 0 < δ) :
    |cosL l b J a (2 - A) u t f Λ - cosL l b J a (2 - A) u t f (cube N)| ≤ 2 * (q ^ 2 * C) * (1 / (lamL l J * (a ^ 2 * N)) * G)
      + ((2 * (C2 + 1) ^ 2 * (I4 + 1) + 2 * (q + 1) ^ 2) * (216 * 256 * R * C) * (1 / (√(lamL l J) * (a * N) ^ 4)) / δ + δ) := by
  have I0 := I4_pos
  have L0 : 0 < lamL l J := lam_pos hl J0
  have N0 : (0:ℝ) < N := by exact_mod_cast N1
  unfold cosL
  set ρ : Site → ℝ := rhoL l J a (cube N) u t f with hρ
  set ρ' : Site → ℝ := rhoL l J a Λ u t f with hρ'
  simp only [obs]
  -- bounds for the functions
  set v : ℝ := volL a (cube N) with hv
  set v' : ℝ := volL a Λ with hv'
  set S : ℝ := ∑ z ∈ cube N, vS a z * (f (stereo fun i => a * z i) * u z) with hSd
  have Se : ∑ z ∈ Λ, vS a z * (f (stereo fun i => a * z i) * u z) = S := (Finset.sum_subset sub fun z _ hz => by rw [out z hz]; ring).symm
  have Sb : |S| ≤ D * U * v := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [hv]; unfold volL
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have p : 0 ≤ vS a z := by unfold vS; positivity
    rw [abs_mul, abs_of_nonneg p, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hf _) (hu z) (abs_nonneg _) D0) p
  set c := 2 / I4 with hc
  have c0 : 0 < c := by positivity
  have iv : ∀ w : ℝ, I4 / 2 ≤ w → 0 < w ∧ 1 / w ≤ c := fun w hw => by
    have w0 : 0 < w := by linarith
    exact ⟨w0, by rw [hc, div_le_div_iff₀ w0 I0]; linarith⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have C20 : 0 ≤ C2 := by rw [hC2]; positivity
  have sq1 : 0 ≤ √√(lamL l J) ∧ √√(lamL l J) ≤ 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (Real.sqrt_le_one.2 l1)⟩
  have v0 : 0 < v := (iv _ H.vW).1
  have v0' : 0 < v' := (iv _ H.vL).1
  have w0 : 0 ≤ v' - v := H.dv
  have vI : v ≤ I4 + 1 := by linarith [H.vU]
  have bd : ∀ w : ℝ, I4 / 2 ≤ w → ∀ x, |t * (√√(lamL l J) / w) + f (stereo fun i => a * x i) - S / w * u x| ≤ q := fun w h3 x => by
    obtain ⟨w0, w1⟩ := iv w h3
    have e1 : |t * (√√(lamL l J) / w)| ≤ |t| * c := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
      rw [abs_of_nonneg (div_nonneg sq1.1 w0.le)]
      exact (div_le_div_of_nonneg_right sq1.2 w0.le).trans w1
    have e2 : |S / w * u x| ≤ D * U * (U * (I4 + 1) * c) := by
      rw [abs_mul, abs_div, abs_of_pos w0, div_eq_mul_one_div]
      calc |S| * (1 / w) * |u x| ≤ D * U * (I4 + 1) * c * U := by
            refine mul_le_mul (mul_le_mul (Sb.trans (mul_le_mul_of_nonneg_left vI (by positivity))) w1 (by positivity) (by positivity)) (hu x) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    calc _ ≤ |t * (√√(lamL l J) / w)| + |f (stereo fun i => a * x i)| + |S / w * u x| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ q := by rw [hq]; exact add_le_add (add_le_add e1 (hf _)) e2
  have rw1 : ∀ x, ρ x = t * (√√(lamL l J) / v) + f (stereo fun i => a * x i) - S / v * u x := fun x => rfl
  have rw2 : ∀ x, ρ' x = t * (√√(lamL l J) / v') + f (stereo fun i => a * x i) - S / v' * u x := fun x => by rw [← Se]; rfl
  -- first step
  have d1 : |gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ (fun φ => Real.cos (Lf J a (cube N) ρ φ)) - gibbsK (phiSpin l b) (siteK J a (2 - A)) (cube N) fun φ => Real.cos (Lf J a (cube N) ρ φ)|
      ≤ 2 * (q ^ 2 * C) * (1 / (lamL l J * (a ^ 2 * N)) * G) := by
    refine (H.trig q q0 ρ fun x _ => by rw [rw1]; exact bd _ H.vW x).trans ?_
    set y := q ^ 2 * C * (1 / (lamL l J * (a ^ 2 * N))) with hy
    have y0 : 0 ≤ y := by positivity
    have ex : Real.exp y - 1 ≤ 2 * y := by
      have h := Real.abs_exp_sub_one_le (x := y) (by rwa [abs_of_nonneg y0])
      rw [abs_of_nonneg y0] at h
      exact (le_abs_self _).trans h
    have P0 : 0 ≤ gibbsK (phiSpin l b) (siteK J a (2 - A)) (cube N) fun φ => Real.exp (q * Lf J a (cube N) (fun _ => 1) φ) := by
      rw [to_all hl J0 a0]; exact avg_nonneg' (lin_sm hl J0 a0 _) _ fun φ => (Real.exp_pos _).le
    calc _ ≤ 2 * y * G := mul_le_mul ex hG P0 (by positivity)
      _ = _ := by rw [hy]; ring
  -- second step
  set d : Site → ℝ := fun x => ρ' x - if x ∈ cube N then ρ x else 0 with hd
  have smul : ∀ (V : Finset Site) (c : ℝ) (F : (Site → ℝ) → ℝ), gibbsK (phiSpin l b) (siteK J a (2 - A)) V (fun φ => c * F φ) = c * gibbsK (phiSpin l b) (siteK J a (2 - A)) V F := fun V c F => by
    rw [to_all hl J0 a0, to_all hl J0 a0, avg_smul']
  have scale : ∀ (V : Finset Site) (M Z : ℝ), 0 ≤ M → (∀ ρ : Site → ℝ, (∀ x, |ρ x| ≤ 1) → gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ (fun φ => Lf J a V ρ φ ^ 2) ≤ Z) →
      ∀ ρ : Site → ℝ, (∀ x, |ρ x| ≤ M) → gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ (fun φ => Lf J a V ρ φ ^ 2) ≤ (M + 1) ^ 2 * Z := fun V M Z M0 h ρ hρ => by
    have M1 : 0 < M + 1 := by linarith
    have k := h (fun x => (M + 1)⁻¹ * ρ x) fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.2 M1), inv_mul_le_iff₀ M1, mul_one]; linarith [hρ x]
    simp only [Lf_smul, mul_pow, smul] at k
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at k
    exact k
  have Et : gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ (fun φ => Lf J a Λ d φ ^ 2) ≤ (2 * (C2 + 1) ^ 2 * (I4 + 1) + 2 * (q + 1) ^ 2) * (216 * 256 * R * C) * (1 / (√(lamL l J) * (a * N) ^ 4)) := by
    set w := v' - v with hw
    have wI : w ≤ I4 + 1 := by linarith [H.vU]
    -- the two parts of `d`
    have e : d = fun x => w * (if x ∈ cube N then (d x / w) else 0) + if x ∈ cube N then 0 else d x := by
      ext x
      by_cases hx : x ∈ cube N
      · simp only [hx, ite_true, add_zero]
        rcases w0.eq_or_lt with h | h
        · have vv : v' = v := by linarith
          have : d x = 0 := by simp only [hd, hx, ite_true]; rw [rw1, rw2, vv, sub_self]
          rw [this, zero_div, mul_zero]
        · field_simp
      · simp only [hx, ite_false, mul_zero, zero_add]
    have b1 : ∀ x, |if x ∈ cube N then d x / w else 0| ≤ C2 := fun x => by
      by_cases hx : x ∈ cube N
      · simp only [hx, ite_true]
        rcases w0.eq_or_lt with h | h
        · rw [← h, div_zero, abs_zero]; exact C20
        · have e : d x / w = -(1 / v * (1 / v')) * (t * √√(lamL l J) - S * u x) := by
            simp only [hd, hx, ite_true]; rw [rw1, rw2, hw]
            have : v' - v ≠ 0 := h.ne'
            field_simp; ring
          have i1 := (iv _ H.vW).2; have i2 := (iv _ H.vL).2
          rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
          have p1 : 1 / v * (1 / v') ≤ c ^ 2 := by rw [pow_two]; exact mul_le_mul i1 i2 (by positivity) c0.le
          have p2 : |t * √√(lamL l J) - S * u x| ≤ |t| + D * U * (I4 + 1) * U := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg sq1.1]; exact mul_le_of_le_one_right (abs_nonneg t) sq1.2
            · rw [abs_mul]; exact mul_le_mul (Sb.trans (mul_le_mul_of_nonneg_left vI (by positivity))) (hu x) (abs_nonneg _) (by positivity)
          calc _ ≤ c ^ 2 * (|t| + D * U * (I4 + 1) * U) := mul_le_mul p1 p2 (abs_nonneg _) (by positivity)
            _ = C2 := by rw [hC2]; ring
      · simp only [hx, ite_false, abs_zero]; exact C20
    have b2 : ∀ x, |d x - (if x ∈ cube N then d x else 0)| ≤ q := fun x => by
      by_cases hx : x ∈ cube N
      · simp only [hx, ite_true, sub_self, abs_zero]; exact q0
      · simp only [hd, hx, ite_false, sub_zero]; rw [rw2]; exact bd _ H.vL x
    have m1 := scale Λ C2 _ C20 H.all _ b1
    have m2 := scale (Λ \ zb N) q _ q0 H.rest _ b2
    have e2 : ∀ φ, Lf J a (Λ \ zb N) (fun x => d x - if x ∈ cube N then d x else 0) φ = Lf J a Λ (fun x => if x ∈ cube N then 0 else d x) φ := fun φ => by
      rw [Lf_in _ _ Finset.sdiff_subset]
      unfold Lf
      refine Finset.sum_congr rfl fun x hx => ?_
      congr 2
      simp only [Finset.mem_sdiff, hx, true_and]
      by_cases k : x ∈ zb N
      · have k' : x ∈ cube N := k
        simp [k, k']
      · have k' : x ∉ cube N := k
        simp [k, k']
    simp only [e2] at m2
    have k := site_two (b := b) hl J0 a0 Λ A (fun x => w * (if x ∈ cube N then (d x / w) else 0)) fun x => if x ∈ cube N then 0 else d x
    rw [← e] at k
    simp only [Lf_smul, mul_pow, smul] at k
    have wQ : w * Q ≤ 216 * 256 * C * (1 / (√(lamL l J) * (a * N) ^ 4)) := by
      have s0 := Real.sqrt_pos.2 L0
      have hQ : Q ≤ C / √(lamL l J) := by rw [le_div_iff₀ s0]; linarith [H.QC]
      calc w * Q ≤ 216 * 256 / (a * N) ^ 4 * (C / √(lamL l J)) := mul_le_mul H.dt hQ H.Q0 (by positivity)
        _ = _ := by field_simp
    calc _ ≤ 2 * (w ^ 2 * ((C2 + 1) ^ 2 * (R * Q))) + 2 * ((q + 1) ^ 2 * (R * w * Q)) := k.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m1 (sq_nonneg _)) zero_le_two) (mul_le_mul_of_nonneg_left m2 zero_le_two))
      _ = (2 * (C2 + 1) ^ 2 * w + 2 * (q + 1) ^ 2) * R * (w * Q) := by ring
      _ ≤ (2 * (C2 + 1) ^ 2 * (I4 + 1) + 2 * (q + 1) ^ 2) * R * (216 * 256 * C * (1 / (√(lamL l J) * (a * N) ^ 4))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left wI (by positivity)) le_rfl) R0.le) wQ (mul_nonneg w0 H.Q0) (by positivity)
      _ = _ := by ring
  have k := site_cos (b := b) hl J0 a0 Λ A ρ' (fun x => if x ∈ cube N then ρ x else 0) δ0
  simp only [← Lf_in J a sub] at k
  have k2 := k.trans (add_le_add (div_le_div_of_nonneg_right Et δ0.le) (le_refl δ))
  have := (abs_sub_le (gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ fun φ => Real.cos (Lf J a Λ ρ' φ)) (gibbsK (phiSpin l b) (siteK J a (2 - A)) Λ fun φ => Real.cos (Lf J a (cube N) ρ φ))
    (gibbsK (phiSpin l b) (siteK J a (2 - A)) (cube N) fun φ => Real.cos (Lf J a (cube N) ρ φ)))
  linarith

/-- The factor in front of a term that tends to zero. -/
lemma small_of {κ : Type} {F : Filter κ} {x y : κ → ℝ} (hx : Tendsto x F (𝓝 0)) (hy : Tendsto y F (𝓝 0)) (P Z : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ i in F, P * x i + (Z * y i / (ε / 4) + ε / 4) < ε := by
  have h : Tendsto (fun i => P * x i + (Z * y i / (ε / 4) + ε / 4)) F (𝓝 (P * 0 + (Z * 0 / (ε / 4) + ε / 4))) := (hx.const_mul P).add (((hy.const_mul Z).div_const _).add tendsto_const_nhds)
  exact h.eventually_lt_const (by rw [mul_zero, mul_zero, zero_div]; linarith)

/-- **The transfer to larger regions**, for the average and the other modes, and the limit of infinite volume. -/
theorem modes_seq {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s : SeqLight l b J a N fun n => cube (N n)) (B : BigCube l J a N) {m : ℕ → ℝ} (m0 : Tendsto m atTop (𝓝 0)) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K)
    (tail : Tendsto (fun n => 1 / (√(lamL (l n) (J n)) * (a n * N n) ^ 4)) atTop (𝓝 0))
    {G : ℕ → ℝ} (hG : ∀ q : ℝ, 0 ≤ q → ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => Real.exp (q * Lf (J n) (a n) (cube (N n)) (fun _ => 1) φ)) ≤ G n)
    (Gt : Tendsto (fun n => 1 / (lamL (l n) (J n) * (a n ^ 2 * N n)) * G n) atTop (𝓝 0))
    {u : ℕ → Site → ℝ} {U : ℝ} (U0 : 0 ≤ U) (hu : ∀ᶠ n in atTop, ∀ x, |u n x| ≤ U) (out : ∀ n, ∀ x ∉ cube (N n), u n x = 0)
    {f : S4 → ℝ} {D : ℝ} (D0 : 0 ≤ D) (hf : ∀ p, |f p| ≤ D) (t : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ Λ : Finset Site, cube (N n) ⊆ Λ → |cosL (l n) (b n) (J n) (a n) (m n) (u n) t f Λ - cosL (l n) (b n) (J n) (a n) (m n) (u n) t f (cube (N n))| < ε) := by
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have hl := s.quartic
  have a0 := s.pos
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => lam_pos (hl n) (J0 n)
  set A : ℕ → ℝ := fun n => 2 - m n with hA
  have mA : ∀ n, m n = 2 - A n := fun n => by simp only [hA]; ring
  have At : Tendsto A atTop (𝓝 2) := by simpa using m0.const_sub 2
  simp only [mA] at hS hG ⊢
  obtain ⟨C, R, Q, C0, R0, ev⟩ := facts s B At hS
  have I0 := I4_pos
  set q := |t| * (2 / I4) + D + D * U * (U * (I4 + 1) * (2 / I4)) with hq
  have q0 : 0 ≤ q := by positivity
  · intro ε ε0
    have x0 : Tendsto (fun n => q ^ 2 * C * (1 / (lamL (l n) (J n) * (a n ^ 2 * N n)))) atTop (𝓝 0) := by simpa using B.big.const_mul (q ^ 2 * C)
    filter_upwards [ev, hu, hG q q0, x0.eventually_le_const one_pos, small_of Gt tail (2 * (q ^ 2 * C)) ((2 * ((|t| * (2 / I4) ^ 2 + D * U * U * (I4 + 1) * (2 / I4) ^ 2) + 1) ^ 2 * (I4 + 1) + 2 * (q + 1) ^ 2) * (216 * 256 * R * C)) ε0]
      with n ⟨h1, h2, _⟩ k1 k2 k3 k4 Λ hΛ
    exact (cube_core (hl n) (J0 n) (a0 n) h1 (B.one n) hΛ (h2 Λ hΛ) C0 R0 U0 k1 (out n) D0 hf t hq rfl k2 k3 (δ := ε / 4) (by positivity)).trans_lt k4

/-- **The infinite lattice** at a fixed `n`, for functions `w` with finite support. -/
theorem lim_core' {l b J a A : ℕ → ℝ} {N : ℕ → ℕ} {R : ℝ} (s : CubeSeq l b J a A N R) (B : BigCube l J a N) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K)
    :
    ∀ᶠ n in atTop, ∀ {U : ℝ}, 0 ≤ U → ∀ {f : S4 → ℝ} {D : ℝ}, 0 ≤ D → (∀ p, |f p| ≤ D) → ∀ t : ℝ, ∀ w : Site → ℝ, (∀ x, |w x| ≤ U) → ∀ M0 : ℕ, (∀ x ∉ cube M0, w x = 0) → ∃ L : ℝ, Tendsto (cosL (l n) (b n) (J n) (a n) (2 - A n) w t f) atTop (𝓝 L) := by
  have J0 : ∀ n, 0 < J n := fun n => (s.crit n).1.1
  have hl := s.quartic
  have a0 := s.pos
  have L0 : ∀ n, 0 < lamL (l n) (J n) := fun n => lam_pos (hl n) (J0 n)
  obtain ⟨C, Q, C0, ev⟩ := facts_core s B hS
  have R0 := s.R0
  have I0 := I4_pos
  · filter_upwards [ev] with n ⟨h1, _, C', Q', G', N', C0', hN', h2⟩ U U0 f D D0 hf t w k1 M0 out
    set q := |t| * (2 / I4) + D + D * U * (U * (I4 + 1) * (2 / I4)) with hq
    have q0 : 0 ≤ q := by positivity
    have L1 := L0 n; have p := a0 n
    set g := 2 * Real.exp (q ^ 2 * G') with hg
    have inv : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have t1 : Tendsto (fun M : ℕ => 1 / (lamL (l n) (J n) * (a n ^ 2 * M))) atTop (𝓝 0) := by
      have := inv.const_mul (1 / (lamL (l n) (J n) * a n ^ 2))
      rw [mul_zero] at this
      exact this.congr fun M => by rw [one_div_mul_one_div]; ring_nf
    have t2 : Tendsto (fun M : ℕ => 1 / (lamL (l n) (J n) * (a n ^ 2 * M)) * g) atTop (𝓝 0) := by simpa using t1.mul_const g
    have t3 : Tendsto (fun M : ℕ => 1 / (√(lamL (l n) (J n)) * (a n * M) ^ 4)) atTop (𝓝 0) := by
      have := (inv.pow 4).const_mul (1 / (√(lamL (l n) (J n)) * a n ^ 4))
      rw [zero_pow (by norm_num), mul_zero] at this
      exact this.congr fun M => by rw [one_div_pow, one_div_mul_one_div]; ring_nf
    have x0 : Tendsto (fun M : ℕ => q ^ 2 * C' * (1 / (lamL (l n) (J n) * (a n ^ 2 * M)))) atTop (𝓝 0) := by simpa using t1.const_mul (q ^ 2 * C')
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε ε0 => ?_)
    obtain ⟨M, m1, m2, m3, m4⟩ := ((eventually_ge_atTop (max 1 N')).and ((x0.eventually_le_const one_pos).and ((small_of t2 t3 (2 * (q ^ 2 * C')) ((2 * ((|t| * (2 / I4) ^ 2 + D * U * U * (I4 + 1) * (2 / I4) ^ 2) + 1) ^ 2 * (I4 + 1) + 2 * (q + 1) ^ 2) * (216 * 256 * R * C')) ε0).and
      (eventually_ge_atTop M0)))).exists
    obtain ⟨f1, f2⟩ := h2 M ((le_max_right _ _).trans m1)
    refine ⟨cube M, fun Λ hΛ => ?_⟩
    have hΛ' : cube M ⊆ Λ := hΛ
    have E1 : gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube M) (fun φ => Real.exp (q * Lf (J n) (a n) (cube M) (fun _ => 1) φ)) ≤ g := by
      have k := site_exp (b := b n) (hl n) (J0 n) (a0 n) (cube M) (f1 Λ hΛ').A0 (ρ := fun _ => q) (fun _ => q0) zero_le_one
      have e : ∀ φ, Lf (J n) (a n) (cube M) (fun _ => q) φ = q * Lf (J n) (a n) (cube M) (fun _ => 1) φ := fun φ => by rw [← Lf_smul]; simp only [mul_one]
      have smul : ∀ (c : ℝ) (F : (Site → ℝ) → ℝ), gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube M) (fun φ => c * F φ) = c * gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube M) F := fun c F => by
        rw [to_all (hl n) (J0 n) (a0 n), to_all (hl n) (J0 n) (a0 n), avg_smul']
      simp only [e, one_mul, one_pow, mul_pow, smul] at k
      have mono : gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube M) (fun φ => Real.exp (q * Lf (J n) (a n) (cube M) (fun _ => 1) φ)) ≤ gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube M) (fun φ => Real.exp |q * Lf (J n) (a n) (cube M) (fun _ => 1) φ|) := by
        simp only [← e]
        simp only [to_all (hl n) (J0 n) (a0 n), Lf_lin (hl n) (J0 n) (a0 n)]
        have te := tame_exps (fun x : cube M => ms (a n) x.1 * q) 1
        have ta := tame_expl (fun x : cube M => ms (a n) x.1 * q) 1
        simp only [one_mul] at te ta
        exact avg_mono' (lin_sm (hl n) (J0 n) (a0 n) _) _ te ta fun φ => Real.exp_le_exp.2 (le_abs_self _)
      exact mono.trans (k.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left f2 (sq_nonneg q))) zero_le_two))
    rw [Real.dist_eq]
    exact (cube_core (hl n) (J0 n) (a0 n) h1 ((le_max_left _ _).trans m1) hΛ' (f1 Λ hΛ') C0' R0 U0 k1 (fun x hx => out x fun h => hx (zb_sub m4 h)) D0 hf t hq rfl E1 m2 (δ := ε / 4) (by positivity)).trans_lt m3

/-- The same for one function. -/
theorem lim_core {l b J a A : ℕ → ℝ} {N : ℕ → ℕ} {R : ℝ} (s : CubeSeq l b J a A N R) (B : BigCube l J a N) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (2 - A n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K)
    {U : ℝ} (U0 : 0 ≤ U) {f : S4 → ℝ} {D : ℝ} (D0 : 0 ≤ D) (hf : ∀ p, |f p| ≤ D) (t : ℝ) :
    ∀ᶠ n in atTop, ∀ w : Site → ℝ, (∀ x, |w x| ≤ U) → ∀ M0 : ℕ, (∀ x ∉ cube M0, w x = 0) → ∃ L : ℝ, Tendsto (cosL (l n) (b n) (J n) (a n) (2 - A n) w t f) atTop (𝓝 L) := by
  exact (lim_core' s B hS).mono fun n h => h U0 D0 hf t

/-- **The infinite lattice** at a fixed `n`, for functions `w` with finite support. -/
theorem lim_seq' {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s : SeqLight l b J a N fun n => cube (N n)) (B : BigCube l J a N) {m : ℕ → ℝ} (m0 : Tendsto m atTop (𝓝 0)) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K)
    :
    ∀ᶠ n in atTop, ∀ {U : ℝ}, 0 ≤ U → ∀ {f : S4 → ℝ} {D : ℝ}, 0 ≤ D → (∀ p, |f p| ≤ D) → ∀ t : ℝ, ∀ w : Site → ℝ, (∀ x, |w x| ≤ U) → ∀ M0 : ℕ, (∀ x ∉ cube M0, w x = 0) → ∃ L : ℝ, Tendsto (cosL (l n) (b n) (J n) (a n) (m n) w t f) atTop (𝓝 L) := by
  obtain ⟨R, S⟩ := cube_seq s (A := fun n => 2 - m n) (by simpa using m0.const_sub 2)
  have := lim_core' S B (K := K) (by simpa only [sub_sub_cancel] using hS)
  simpa only [sub_sub_cancel] using this

/-- The same for one function. -/
theorem lim_seq {l b J a : ℕ → ℝ} {N : ℕ → ℕ} (s : SeqLight l b J a N fun n => cube (N n)) (B : BigCube l J a N) {m : ℕ → ℝ} (m0 : Tendsto m atTop (𝓝 0)) {K : ℝ}
    (hS : ∀ᶠ n in atTop, gibbsK (phiSpin (l n) (b n)) (siteK (J n) (a n) (m n)) (cube (N n)) (fun φ => avgL (l n) (J n) (a n) (cube (N n)) φ ^ 2) ≤ K)
    {U : ℝ} (U0 : 0 ≤ U) {f : S4 → ℝ} {D : ℝ} (D0 : 0 ≤ D) (hf : ∀ p, |f p| ≤ D) (t : ℝ) :
    ∀ᶠ n in atTop, ∀ w : Site → ℝ, (∀ x, |w x| ≤ U) → ∀ M0 : ℕ, (∀ x ∉ cube M0, w x = 0) → ∃ L : ℝ, Tendsto (cosL (l n) (b n) (J n) (a n) (m n) w t f) atTop (𝓝 L) := by
  exact (lim_seq' s B m0 hS).mono fun n h => h U0 D0 hf t

end FlatTriviality
