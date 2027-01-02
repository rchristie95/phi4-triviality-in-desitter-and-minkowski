import RealTime.AdsMUp
/-!
# The limit of the two-point functions for all test functions

`two_law`: `⟨φ(f) φ(h)⟩ → r ∬ f h KA α` for all continuous `f, h` with compact support in the half-space.  `TG_inj`: the limit determines `α`.  `inf_law`: the limit is zero if `m_n/scl → ∞`.
-/
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.AdsM
open Rg RealTime.Mass RealTime.Soft DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4)

/-- A positive bilinear form on test functions of the half-space. -/
structure PF (B : (E4 → ℝ) → (E4 → ℝ) → ℝ) : Prop where
  lin : ∀ {f g h : E4 → ℝ}, Inside f → Inside g → Inside h → ∀ p q : ℝ, B (fun y => p * f y + q * g y) h = p * B f h + q * B g h
  symm : ∀ f h, B f h = B h f
  nn : ∀ {f h : E4 → ℝ}, Inside f → Inside h → (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ h y) → 0 ≤ B f h

namespace PF
variable {B : (E4 → ℝ) → (E4 → ℝ) → ℝ}

lemma lin' (P : PF B) {f g h : E4 → ℝ} (hf : Inside f) (hg : Inside g) (hh : Inside h) (p q : ℝ) : B h (fun y => p * f y + q * g y) = p * B h f + q * B h g := by
  rw [P.symm, P.lin hf hg hh, P.symm f, P.symm g]

lemma bd (P : PF B) {u v χ : E4 → ℝ} (hu : Inside u) (hv : Inside v) (hχ : Inside χ) {s t : ℝ} (us : ∀ y, |u y| ≤ s * χ y) (vt : ∀ y, |v y| ≤ t * χ y) : |B u v| ≤ s * t * B χ χ := by
  have e : ∀ e1 e2 : ℝ, B (fun y => s * χ y + e1 * u y) (fun y => t * χ y + e2 * v y) = s * t * B χ χ + s * e2 * B χ v + e1 * t * B u χ + e1 * e2 * B u v := fun e1 e2 => by
    rw [P.lin hχ hu (lin_in hχ hv _ _), P.lin' hχ hv hχ, P.lin' hχ hv hu]; ring
  have n1 : ∀ y, 0 ≤ s * χ y + 1 * u y := fun y => by linarith [neg_abs_le (u y), us y]
  have n2 : ∀ y, 0 ≤ s * χ y + (-1) * u y := fun y => by linarith [le_abs_self (u y), us y]
  have n3 : ∀ y, 0 ≤ t * χ y + 1 * v y := fun y => by linarith [neg_abs_le (v y), vt y]
  have n4 : ∀ y, 0 ≤ t * χ y + (-1) * v y := fun y => by linarith [le_abs_self (v y), vt y]
  have k1 := P.nn (lin_in hχ hu _ _) (lin_in hχ hv _ _) n1 n3
  have k2 := P.nn (lin_in hχ hu _ _) (lin_in hχ hv _ _) n2 n4
  have k3 := P.nn (lin_in hχ hu _ _) (lin_in hχ hv _ _) n1 n4
  have k4 := P.nn (lin_in hχ hu _ _) (lin_in hχ hv _ _) n2 n3
  rw [e] at k1 k2 k3 k4
  rw [abs_le]; constructor <;> linarith

end PF

/-- One smooth cutoff for a test function. -/
lemma cut_one {f : E4 → ℝ} (hf : Inside f) : ∃ δ R K : ℝ, 0 < δ ∧ 0 < K ∧ (∀ y, f y ≠ 0 → δ ≤ y 3 ∧ ∑ i, y i ^ 2 ≤ R) ∧ ∀ y, |f y| ≤ K := by
  obtain ⟨ρ, δ, M, T⟩ := tst_in hf
  refine ⟨δ, 4 * ρ ^ 2, M + 1, T.δ0, by linarith [T.M0], fun y hy => ⟨T.low y hy, ?_⟩, fun y => (T.bd y).trans (by linarith)⟩
  calc _ ≤ ∑ _i : Fin 4, ρ ^ 2 := Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm y i).trans (T.far y hy)) 2
    _ = _ := by simp

lemma cut_two {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) : ∃ χ : E4 → ℝ, ∃ K : ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ Inside χ ∧ (∀ y, 0 ≤ χ y) ∧ 0 < K ∧ (∀ y, f y ≠ 0 → χ y = 1) ∧ (∀ y, h y ≠ 0 → χ y = 1) ∧ (∀ y, |f y| ≤ K) ∧ ∀ y, |h y| ≤ K := by
  obtain ⟨δ, R, K, δ0, K0, H, M⟩ := cut_one hf
  obtain ⟨δ', R', K', δ0', K0', H', M'⟩ := cut_one hh
  have e0 : 0 < min δ δ' := lt_min δ0 δ0'
  refine ⟨chI (min δ δ') (max R R'), max K K', chI_smooth _ _, chI_in e0 _, chI_nn _ _, lt_max_of_lt_left K0, fun y hy => chI_one e0 ?_ ((H y hy).2.trans (le_max_left _ _)), fun y hy => chI_one e0 ?_ ((H' y hy).2.trans (le_max_right _ _)),
    fun y => (M y).trans (le_max_left _ _), fun y => (M' y).trans (le_max_right _ _)⟩
  · linarith [min_le_left δ δ', (H y hy).1]
  · linarith [min_le_right δ δ', (H' y hy).1]

/-- **From smooth nonnegative test functions to all.** -/
theorem PF.lim {B : ℕ → (E4 → ℝ) → (E4 → ℝ) → ℝ} {B' : (E4 → ℝ) → (E4 → ℝ) → ℝ} (P : ∀ n, PF (B n)) (P' : PF B')
    (H : ∀ f h, ContDiff ℝ (⊤ : ℕ∞) f → Inside f → (∀ y, 0 ≤ f y) → ContDiff ℝ (⊤ : ℕ∞) h → Inside h → (∀ y, 0 ≤ h y) → Tendsto (fun n => B n f h) atTop (𝓝 (B' f h)))
    {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) : Tendsto (fun n => B n f h) atTop (𝓝 (B' f h)) := by
  obtain ⟨χ, K, sχ, iχ, χ0, K0, f1, h1, fK, hK⟩ := cut_two hf hh
  -- smooth functions of any sign
  have S : ∀ u v : E4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → Inside u → ContDiff ℝ (⊤ : ℕ∞) v → Inside v → (∀ y, |u y| ≤ (K + 1) * χ y) → (∀ y, |v y| ≤ (K + 1) * χ y) → Tendsto (fun n => B n u v) atTop (𝓝 (B' u v)) := fun u v su iu sv iv ub vb => by
    have pp : ∀ {w : E4 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) w → Inside w → (∀ y, |w y| ≤ (K + 1) * χ y) → ContDiff ℝ (⊤ : ℕ∞) (fun y => 1 * w y + (K + 1) * χ y) ∧ Inside (fun y => 1 * w y + (K + 1) * χ y) ∧ ∀ y, 0 ≤ 1 * w y + (K + 1) * χ y :=
      fun {w} sw iw wb => ⟨(contDiff_const.mul sw).add (contDiff_const.mul sχ), lin_in iw iχ _ _, fun y => by linarith [neg_abs_le (w y), wb y]⟩
    obtain ⟨a1, a2, a3⟩ := pp su iu ub
    obtain ⟨b1, b2, b3⟩ := pp sv iv vb
    have e : ∀ {C : (E4 → ℝ) → (E4 → ℝ) → ℝ}, PF C → C u v = C (fun y => 1 * u y + (K + 1) * χ y) (fun y => 1 * v y + (K + 1) * χ y) - (K + 1) * C (fun y => 1 * u y + (K + 1) * χ y) χ - (K + 1) * C χ (fun y => 1 * v y + (K + 1) * χ y) + (K + 1) * (K + 1) * C χ χ := fun C => by
      rw [C.lin iu iχ b2, C.lin iu iχ iχ, C.lin' iv iχ iu, C.lin' iv iχ iχ]; ring
    simp only [e (P _), e P']
    exact (((H _ _ a1 a2 a3 b1 b2 b3).sub ((H _ _ a1 a2 a3 sχ iχ χ0).const_mul _)).sub ((H _ _ sχ iχ χ0 b1 b2 b3).const_mul _)).add ((H _ _ sχ iχ χ0 sχ iχ χ0).const_mul _)
  have Sχ := H χ χ sχ iχ χ0 sχ iχ χ0
  set T := B' χ χ with hT
  have T0 : 0 ≤ T := P'.nn iχ iχ χ0 χ0
  rw [Metric.tendsto_atTop']
  intro ε ε0
  set η := min 1 (ε / (4 * ((2 * K + 1) * (T + 1)))) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := min_le_left _ _
  have η2 : η * ((2 * K + 1) * (T + 1)) ≤ ε / 4 := by
    calc _ ≤ ε / (4 * ((2 * K + 1) * (T + 1))) * ((2 * K + 1) * (T + 1)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have ap : ∀ {w : E4 → ℝ}, Inside w → (∀ y, w y ≠ 0 → χ y = 1) → (∀ y, |w y| ≤ K) → ∃ g, ContDiff ℝ (⊤ : ℕ∞) g ∧ Inside g ∧ (∀ y, |w y - g y| ≤ η * χ y) ∧ (∀ y, |g y| ≤ (K + 1) * χ y) ∧ ∀ y, |w y| ≤ K * χ y := fun {w} iw w1 wK => by
    obtain ⟨g, sg, gd, gs⟩ := iw.1.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => η) continuous_const fun _ => η0
    have z : ∀ y, w y = 0 → g y = 0 := fun y hy => by by_contra k; exact gs k hy
    refine ⟨g, sg, ⟨sg.continuous, iw.2.1.mono gs, (closure_mono gs).trans iw.2.2⟩, fun y => ?_, fun y => ?_, fun y => ?_⟩ <;> by_cases k : w y = 0
    · rw [z y k, k]; simpa using mul_nonneg η0.le (χ0 y)
    · rw [w1 y k, mul_one, abs_sub_comm]; exact (gd y).le
    · rw [z y k, abs_zero]; exact mul_nonneg (by linarith) (χ0 y)
    · rw [w1 y k, mul_one]
      have a := gd y
      rw [Real.dist_eq] at a
      have := abs_add_le (g y - w y) (w y)
      rw [sub_add_cancel] at this
      linarith [wK y]
    · rw [k, abs_zero]; exact mul_nonneg K0.le (χ0 y)
    · rw [w1 y k, mul_one]; exact wK y
  obtain ⟨g, sg, ig, d1, g1, fχ⟩ := ap hf f1 fK
  obtain ⟨k, sk, ik, d2, k1, hχ⟩ := ap hh h1 hK
  have sm : ∀ {u v : E4 → ℝ}, Inside u → Inside v → Inside fun y => u y - v y := fun {u v} iu iv => by
    have := lin_in iu iv 1 (-1)
    rwa [show (fun y => 1 * u y + -1 * v y) = fun y => u y - v y from funext fun y => by ring] at this
  have cmp : ∀ {C : (E4 → ℝ) → (E4 → ℝ) → ℝ}, PF C → |C f h - C g k| ≤ η * (2 * K + 1) * C χ χ := fun {C} PC => by
    have e1 : C f h - C g k = C (fun y => f y - g y) h + C g (fun y => h y - k y) := by
      have a := PC.lin hf ig hh 1 (-1)
      have b := PC.lin' hh ik ig 1 (-1)
      rw [show (fun y => 1 * f y + -1 * g y) = fun y => f y - g y from funext fun y => by ring] at a
      rw [show (fun y => 1 * h y + -1 * k y) = fun y => h y - k y from funext fun y => by ring] at b
      rw [a, b]; ring
    rw [e1]
    have a := PC.bd (sm hf ig) hh iχ d1 hχ
    have b := PC.bd ig (sm hh ik) iχ g1 d2
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add a b
      _ = _ := by ring
  have S1 := S g k sg ig sk ik g1 k1
  have ev := (Sχ.eventually (gt_mem_nhds (show T < T + 1 by linarith))).and ((Metric.tendsto_nhds.1 S1) (ε / 4) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn.le
  rw [Real.dist_eq] at h2 ⊢
  have c1 := cmp (P n)
  have c2 := cmp P'
  have b1 : η * (2 * K + 1) * B n χ χ ≤ ε / 4 := le_trans (by rw [mul_assoc]; gcongr) η2
  have b2 : η * (2 * K + 1) * B' χ χ ≤ ε / 4 := le_trans (by rw [mul_assoc]; gcongr; linarith) η2
  calc |B n f h - B' f h| = |(B n f h - B n g k) + (B n g k - B' g k) - (B' f h - B' g k)| := by congr 1; ring
    _ ≤ |B n f h - B n g k| + |B n g k - B' g k| + |B' f h - B' g k| := (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ < ε := by linarith

lemma PF_TG {α : ℝ} (α1 : 1 ≤ α) {r : ℝ} (r0 : 0 ≤ r) : PF fun f h => r * TG α f h :=
  ⟨fun hf hg hh p q => by rw [TG_add α1 hf hg hh]; ring, fun f h => by rw [TG_symm], fun hf hh f0 h0 => mul_nonneg r0 (TG_nn α1 hf hh f0 h0)⟩

lemma PF_A2 {l b m a : ℝ} (hl : 0 < l) (a0 : 0 < a) (m0 : 0 ≤ m) {σ : ProbabilityMeasure (Site → ℝ)} (hσ : AdsState (phiSpin l b) (phiK 1 (-2 + m)) σ) : PF (A2 σ a) := by
  have t := st_half hl hσ
  have g0 := fun x (hx : HS x) => (half_bd m0 hx).1
  exact ⟨fun hf hg hh p q => A2_lin hl a0 t g0 hf.2.1 hg.2.1 hh.2.1 p q, fun f h => A2_symm _ _ _ _, fun hf hh f0 h0 => A2_nn hl a0 t g0 (fun x hx => (half_bd m0 hx).2) hf.2.1 hh.2.1 f0 h0 fun x hx => ⟨ins_zero a0 (ins_out hf) hx, ins_zero a0 (ins_out hh) hx⟩⟩

section main
variable {F : sm_Fam} {b : ℝ} (C : Ctx F b) {a m : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (m0 : ∀ n, 0 ≤ m n) (hσ : ∀ n, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2 + m n)) (σ n))
include C a0 ha m0 hσ

/-- **The two-point functions.** -/
theorem two_law (HS' : FamS F) {α : ℝ} (α1 : 1 ≤ α) (hM : Tendsto (fun n => m n / scl F (a n)) atTop (𝓝 (α * (α - 1)))) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) :
    Tendsto (fun n => A2 (σ n) (a n) f h) atTop (𝓝 (F.r * TG α f h)) := by
  refine PF.lim (fun n => PF_A2 C.l0 (a0 n) (m0 n) (hσ n)) (PF_TG α1 C.r0.le) (fun f h sf hf f0 sh hh h0 => ?_) hf hh
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  filter_upwards [low_law C a0 ha m0 α1 hM hσ sf hf f0 sh hh h0 (half_pos ε0), upp_law C HS' a0 ha m0 α1 hM hσ sf hf f0 sh hh h0 (half_pos ε0)] with n h1 h2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end main

/-- Monotonicity in the mass. -/
lemma mono_law {l b : ℝ} (hl : 0 < l) {a m m' : ℝ} {σ σ' : ProbabilityMeasure (Site → ℝ)} (a0 : 0 < a) (hσ : AdsState (phiSpin l b) (phiK 1 (-2 + m)) σ) (hσ' : AdsState (phiSpin l b) (phiK 1 (-2 + m')) σ') (m0' : 0 ≤ m') (le : m' ≤ m) {f h : E4 → ℝ} (hf : Inside f) (hh : Inside h) (f0 : ∀ y, 0 ≤ f y) (h0 : ∀ y, 0 ≤ h y) :
    A2 σ a f h ≤ A2 σ' a f h :=
  have m0 := m0'.trans le
  A2_le hl a0 (st_half hl hσ) (st_half hl hσ') (fun x hx => (half_bd m0 hx).1) (fun x hx => (half_bd m0' hx).1) hf.2.1 hh.2.1 f0 h0 (fun x hx => ⟨ins_zero a0 (ins_out hf) hx, ins_zero a0 (ins_out hh) hx⟩) fun x y hx hy =>
    cmp_two hl (st_half hl hσ) (st_half hl hσ') (fun _ h => h) (fun x hx => (half_bd m0 hx).1) (fun x hx => (half_bd m0 hx).2) (fun x hx => (half_bd m0' hx).1) (fun x hx => (half_bd m0' hx).2.trans le) (fun x hx => by gcongr) hx hy

end RealTime.AdsM
