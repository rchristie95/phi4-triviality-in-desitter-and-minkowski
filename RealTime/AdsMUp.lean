import RealTime.AdsMWc
/-!
# The upper bound

`upp_law`: in the half-space model with the bare mass `-2 + m_n`, `m_n/scl(a_n) → α(α-1)`, `α ≥ 1`: `limsup ⟨φ(f)φ(h)⟩ ≤ r ∬ f h KA α` for smooth `f, h ≥ 0` with compact support in the half-space.
The half-space is compared with `ℤ⁴` with a wall behind the boundary and a part of the mass term, for which the soft law holds; the barrier of `RealTime/AdsMWb.lean` turns this, with the lower bound, into an upper bound.
-/
open MeasureTheory Filter Topology FlatTriviality
namespace RealTime.AdsM
open Rg RealTime.Mass RealTime.Soft DSTriviality DSTriviality.Flat
open DSTriviality.Current (Z4)

/-- One spacing: the comparison. -/
lemma upp_one {l b α r η : ℝ} (hl : 0 < l) {f h : E4 → ℝ} {c M' : ℝ} {B ρ V p Pw : E4 → ℝ} (E : Bar α r η f h c M' B ρ V p) (hf : Inside f) (f0 : ∀ y, 0 ≤ f y) (hh : Inside h) (h0 : ∀ y, 0 ≤ h y)
    (cPw : Continuous Pw) (kPw : HasCompactSupport Pw) (Pw0 : ∀ y, 0 ≤ Pw y) (Pwz : ∀ y : E4, 0 < y 3 → Pw y = 0) {a z m : ℝ} (a0 : 0 < a) (z0 : 0 < z) (m0 : 0 ≤ m) (bg : z * M' ≤ m) {σ ν ν' : ProbabilityMeasure (Site → ℝ)}
    (hσ : AdsState (phiSpin l b) (phiK 1 (-2 + m)) σ) (hν : StateK (phiSpin l b) (potK a z fun y => V y + Pw y) ν) (hν' : StateK (phiSpin l b) (potK a z Pw) ν') :
    A2 σ a f h ≤ c * A2 ν a (fun y => -lap B y + (V y + Pw y) * B y) h + c * A2 ν' a ρ h - A2 σ a p h := by
  have tν := st_pot hl hν
  have tν' := st_pot hl hν'
  have tσ := st_half hl hσ
  obtain ⟨BP, hBP⟩ := (E.kV.add kPw).exists_bound_of_continuous (E.sV.continuous.add cPw)
  have q0 : 0 ≤ a ^ 2 * z := by positivity
  have P0 : ∀ y, 0 ≤ V y + Pw y := fun y => add_nonneg (E.V0 y) (Pw0 y)
  have PP : ∀ y, Pw y ≤ V y + Pw y := fun y => le_add_of_nonneg_left (E.V0 y)
  have g0 : ∀ x : Z4, True → 0 ≤ a ^ 2 * z * (V (fun i => a * x i) + Pw fun i => a * x i) := fun x _ => mul_nonneg q0 (P0 _)
  have g0' : ∀ x : Z4, True → 0 ≤ a ^ 2 * z * Pw fun i => a * x i := fun x _ => mul_nonneg q0 (Pw0 _)
  have gU : ∀ x : Z4, True → a ^ 2 * z * (V (fun i => a * x i) + Pw fun i => a * x i) ≤ max m (a ^ 2 * z * BP) := fun x _ => (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hBP _)) q0).trans (le_max_right _ _)
  have gU' : ∀ x : Z4, True → a ^ 2 * z * Pw (fun i => a * x i) ≤ max m (a ^ 2 * z * BP) := fun x _ => (mul_le_mul_of_nonneg_left (PP _) q0).trans (gU x trivial)
  have h0σ : ∀ x, HS x → 0 ≤ m / (x 3 : ℝ) ^ 2 := fun x hx => (half_bd m0 hx).1
  have hUσ : ∀ x, HS x → m / (x 3 : ℝ) ^ 2 ≤ max m (a ^ 2 * z * BP) := fun x hx => (half_bd m0 hx).2.trans (le_max_left _ _)
  have out : ∀ {u : E4 → ℝ}, Inside u → ∀ x : Z4, ¬ HS x → u (fun i => a * x i) = 0 ∧ h (fun i => a * x i) = 0 := fun iu x hx => ⟨ins_zero a0 (ins_out iu) hx, ins_zero a0 (ins_out hh) hx⟩
  have c1 : ∀ x y, HS x → HS y → S2 σ x y ≤ S2 ν x y := fun x y hx hy => by
    refine cmp_two hl tσ tν (fun _ _ => trivial) h0σ hUσ g0 gU (fun x hx => ?_) hx hy
    have x0 : (0 : ℝ) < x 3 := by exact_mod_cast hx
    have e : V (fun i => a * x i) + Pw (fun i => a * x i) ≤ M' / (a * x 3) ^ 2 := by
      rw [Pwz _ (show 0 < a * (x 3 : ℝ) by positivity), add_zero]; exact E.Vl _
    calc _ ≤ a ^ 2 * z * (M' / (a * x 3) ^ 2) := mul_le_mul_of_nonneg_left e q0
      _ = z * M' / (x 3 : ℝ) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have a1 := A2_le hl a0 tσ tν h0σ g0 hf.2.1 hh.2.1 f0 h0 (out hf) c1
  have a2 := A2_le hl a0 tσ tν h0σ g0 E.ip.2.1 hh.2.1 E.p0 h0 (out E.ip) c1
  have a3 := A2_le hl a0 tν tν' g0 g0' E.iρ.2.1 hh.2.1 E.ρ0 h0 (fun x hx => absurd trivial hx) fun x y hx hy =>
    cmp_two hl tν tν' (fun _ _ => trivial) g0 gU g0' gU' (fun x _ => mul_le_mul_of_nonneg_left (PP _) q0) hx hy
  have kQ : HasCompactSupport fun y => -lap B y + (V y + Pw y) * B y := (lap_cpt E.iB.2.1).neg.add E.iB.2.1.mul_left
  have fe : f = fun y => 1 * (c * (-lap B y + (V y + Pw y) * B y) + c * ρ y) + (-1) * p y := funext fun y => by
    rw [E.eq y]
    by_cases y0 : 0 < y 3
    · rw [Pwz y y0]; ring
    · rw [ins_out E.iB y (not_lt.1 y0)]; ring
  have sum : A2 ν a f h = c * A2 ν a (fun y => -lap B y + (V y + Pw y) * B y) h + c * A2 ν a ρ h - A2 ν a p h := by
    conv_lhs => rw [fe]
    have k1 : HasCompactSupport fun y => c * (-lap B y + (V y + Pw y) * B y) + c * ρ y := (cmul_cpt kQ c).add (cmul_cpt E.iρ.2.1 c)
    refine (A2_lin hl a0 tν g0 k1 E.ip.2.1 hh.2.1 1 (-1)).trans ?_
    rw [A2_lin hl a0 tν g0 kQ E.iρ.2.1 hh.2.1]
    ring
  have := mul_le_mul_of_nonneg_left a3 E.c0
  linarith

theorem upp_law0 {F : sm_Fam} {b : ℝ} (C : Ctx F b) (HS' : FamS F) {a m : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (zp : ∀ n, 0 < scl F (a n)) (m0 : ∀ n, 0 ≤ m n) {α : ℝ} (α1 : 1 ≤ α) (hM : Tendsto (fun n => m n / scl F (a n)) atTop (𝓝 (α * (α - 1))))
    (hσ : ∀ n, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2 + m n)) (σ n)) {f h : E4 → ℝ} (sf : ContDiff ℝ (⊤ : ℕ∞) f) (hf : Inside f) (f0 : ∀ y, 0 ≤ f y) (sh : ContDiff ℝ (⊤ : ℕ∞) h) (hh : Inside h) (h0 : ∀ y, 0 ≤ h y) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ n in atTop, A2 (σ n) (a n) f h ≤ F.r * TG α f h + η := by
  have r0 := C.r0
  obtain ⟨c, M', B, ρ, V, p, E⟩ := bar_data α1 r0 η0 sf hf sh hh h0
  have c0 := E.c0
  have big : ∀ᶠ n in atTop, scl F (a n) * M' ≤ m n := by
    rcases eq_or_lt_of_le (show 0 ≤ α * (α - 1) from mul_nonneg (by linarith) (by linarith)) with z | z
    · filter_upwards with n; rw [E.Mz z.symm, mul_zero]; exact m0 n
    · filter_upwards [hM.eventually (lt_mem_nhds (E.Ml z))] with n hn
      rw [lt_div_iff₀ (zp n)] at hn; linarith
  obtain ⟨Pw, sPw, kPw, Pw0, Pwz, HPw⟩ := wall_pot C HS' E.iρ hh E.ρ0 h0 (show 0 < η / (8 * (F.r * c + 1)) by positivity)
  have e3 : c * (F.r * (η / (8 * (F.r * c + 1)))) ≤ η / 8 := by
    have h2 : F.r * c * (η / (8 * (F.r * c + 1))) ≤ (F.r * c + 1) * (η / (8 * (F.r * c + 1))) := by gcongr; linarith
    have h3 : (F.r * c + 1) * (η / (8 * (F.r * c + 1))) = η / 8 := by field_simp
    linarith
  have sP : ContDiff ℝ (⊤ : ℕ∞) fun y => V y + Pw y := E.sV.add sPw
  have kP : HasCompactSupport fun y => V y + Pw y := E.kV.add kPw
  have P0 : ∀ y, 0 ≤ V y + Pw y := fun y => add_nonneg (E.V0 y) (Pw0 y)
  choose ν hν using fun n => pot_exist (b := b) C.l0 (a n) (scl F (a n)) (V := fun y => V y + Pw y) (zp n).le P0
  choose ν' hν' using fun n => pot_exist (b := b) C.l0 (a n) (scl F (a n)) (V := Pw) (zp n).le Pw0
  have L1 := soft_one C.hb C.eν C.hq HS' sP kP P0 a0 ha hν ((lap_smooth E.sB).continuous.neg.add (sP.continuous.mul E.sB.continuous)) ((lap_cpt E.iB.2.1).neg.add E.iB.2.1.mul_left) hh.1 hh.2.1 (solves_classical (V := fun y => V y + Pw y) E.sB E.iB.2.1)
  have L2 := HPw a ν' a0 ha hν'
  have L3 := low_law C a0 ha m0 α1 hM hσ E.sp E.ip E.p0 sh hh h0 (show 0 < η / 8 by positivity)
  have I : (∫ x, h x * B x) = ∫ y, B y * h y := by congr 1; ext y; ring
  rw [I] at L1
  have lt1 : F.r * (∫ y, B y * h y) < F.r * (∫ y, B y * h y) + η / (8 * (c + 1)) := lt_add_of_pos_right _ (by positivity)
  filter_upwards [L1.eventually (gt_mem_nhds lt1), L2, L3, big] with n l1 l2 l3 bg
  have U := upp_one C.l0 E hf f0 hh h0 sPw.continuous kPw Pw0 Pwz (a0 n) (zp n) (m0 n) bg (hσ n) (hν n) (hν' n)
  have b1 := mul_le_mul_of_nonneg_left l1.le c0
  have b1' : c * A2 (ν n) (a n) (fun y => -lap B y + (V y + Pw y) * B y) h ≤ c * (F.r * (∫ y, B y * h y) + η / (8 * (c + 1))) := b1
  have h2 : c * (η / (8 * (c + 1))) ≤ (c + 1) * (η / (8 * (c + 1))) := by gcongr; linarith
  have h3 : (c + 1) * (η / (8 * (c + 1))) = η / 8 := by field_simp
  have b2 := mul_le_mul_of_nonneg_left l2 c0
  have fin := E.fin
  generalize A2 (ν n) (a n) (fun y => -lap B y + (V y + Pw y) * B y) h = X1 at U b1'
  generalize (∫ y, B y * h y) = X2 at b1' fin
  linarith

/-- **The upper bound.** -/
theorem upp_law {F : sm_Fam} {b : ℝ} (C : Ctx F b) (HS' : FamS F) {a m : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} (a0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0)) (m0 : ∀ n, 0 ≤ m n) {α : ℝ} (α1 : 1 ≤ α) (hM : Tendsto (fun n => m n / scl F (a n)) atTop (𝓝 (α * (α - 1))))
    (hσ : ∀ n, AdsState (phiSpin (F.l / 4) b) (phiK 1 (-2 + m n)) (σ n)) {f h : E4 → ℝ} (sf : ContDiff ℝ (⊤ : ℕ∞) f) (hf : Inside f) (f0 : ∀ y, 0 ≤ f y) (sh : ContDiff ℝ (⊤ : ℕ∞) h) (hh : Inside h) (h0 : ∀ y, 0 ≤ h y) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ n in atTop, A2 (σ n) (a n) f h ≤ F.r * TG α f h + η := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall a0⟩).eventually (scl_pos C))
  have := upp_law0 C HS' (a := fun n => a (n + N)) (m := fun n => m (n + N)) (σ := fun n => σ (n + N)) (fun n => a0 _) (ha.comp (tendsto_add_atTop_nat N)) (fun n => hN _ (Nat.le_add_left _ _)) (fun n => m0 _) α1 (hM.comp (tendsto_add_atTop_nat N)) (fun n => hσ _) sf hf f0 sh hh h0 η0
  obtain ⟨K, hK⟩ := eventually_atTop.1 this
  refine eventually_atTop.2 ⟨K + N, fun n hn => ?_⟩
  have := hK (n - N) (by omega)
  rwa [show n - N + N = n by omega] at this

end RealTime.AdsM
