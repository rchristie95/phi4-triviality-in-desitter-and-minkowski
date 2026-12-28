import FixedCoupling.BridgeSphereLaw
import FixedCoupling.TiltCore

/-! The model with a source in one region, in terms of the law of `(ampY, ψ(1), ψ(f_1), …, ψ(f_k))` without a source. -/

open MeasureTheory ProbabilityTheory Filter Topology
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

/-- `ℝ × ℝ^k`. -/
abbrev RE (k : ℕ) := ℝ × EuclideanSpace ℝ (Fin k)

/-- The parameters of the averages and of the source: `A = p₁ y + p₂ s`, `S = h (p₃ y + p₄ s)`, with `s = ψ(1)`. -/
abbrev PS := (ℝ × ℝ) × ℝ × ℝ

/-- `(V_Λ)⁻¹ ∫_Λ u`. -/
noncomputable def cU (a : ℝ) (Λ : Finset Site) (u : Site → ℝ) : ℝ := (∑ x ∈ Λ, vS a x * u x) / volL a Λ

noncomputable def parA (A : Avg) (l J a : ℝ) (Λ : Finset Site) (u : Site → ℝ) : ℝ × ℝ :=
  match A with
  | .low => (1, 0)
  | .plain => (cU a Λ u, √√(lamL l J) / volL a Λ)

noncomputable def parS (S : Src) (l J a : ℝ) (Λ : Finset Site) (u : Site → ℝ) : ℝ × ℝ :=
  match S with
  | .low => (I4, 0)
  | .plain => (I4 * cU a Λ u, I4 * (√√(lamL l J) / volL a Λ))
  | .field => (volL a Λ * cU a Λ u, √√(lamL l J))

noncomputable def par (A : Avg) (S : Src) (l J a : ℝ) (Λ : Finset Site) (u : Site → ℝ) : PS := (parA A l J a Λ u, parS S l J a Λ u)

/-- The test functions with `1` in front. -/
def fc {k : ℕ} (f : Fin k → R5 → ℝ) : Fin (k + 1) → R5 → ℝ := Fin.cons (fun _ => 1) f

/-- Leave out `s`. -/
noncomputable def tl {k : ℕ} (z : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i => z i.succ

lemma tl_cont {k : ℕ} : Continuous (tl (k := k)) := by unfold tl; fun_prop

/-- The vector, and the exponent of the source. -/
noncomputable def piP {k : ℕ} (p : PS) (z : RE (k + 1)) : RE k := (p.1.1 * z.1 + p.1.2 * z.2 0, tl z.2)
noncomputable def thP {k : ℕ} (h : ℝ) (p : PS) (z : RE (k + 1)) : ℝ := h * (p.2.1 * z.1 + p.2.2 * z.2 0)

lemma piP_cont {k : ℕ} : Continuous fun q : PS × RE (k + 1) => piP q.1 q.2 := by
  unfold piP
  exact (by fun_prop : Continuous fun q : PS × RE (k + 1) => q.1.1.1 * q.2.1 + q.1.1.2 * q.2.2 0).prodMk (tl_cont.comp (continuous_snd.comp continuous_snd))

lemma thP_cont {k : ℕ} (h : ℝ) : Continuous fun q : PS × RE (k + 1) => thP h q.1 q.2 := by unfold thP; fun_prop

lemma psi_one (J a : ℝ) (Λ : Finset Site) (u φ : Site → ℝ) : psiL J a Λ u (fun _ => 1) φ = ∑ x ∈ Λ, vS a x * chiL J a φ x - ampL J a Λ u φ * ∑ x ∈ Λ, vS a x * u x := by
  unfold psiL
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The plain average in terms of the amplitude and `ψ(1)`. -/
lemma avgL_two {l J a : ℝ} {Λ : Finset Site} (v0 : volL a Λ ≠ 0) (u φ : Site → ℝ) : avgL l J a Λ φ = cU a Λ u * ampY l J a Λ u φ + √√(lamL l J) / volL a Λ * psiL J a Λ u (fun _ => 1) φ := by
  rw [psi_one]
  have e : avgL l J a Λ φ = √√(lamL l J) * ((∑ x ∈ Λ, vS a x * chiL J a φ x) / volL a Λ) := rfl
  rw [e]; unfold cU ampY; field_simp; ring

lemma src_two {l J a : ℝ} {Λ : Finset Site} (v0 : volL a Λ ≠ 0) (S : Src) (h : ℝ) (u φ : Site → ℝ) :
    S.val h l J a Λ u φ = h * ((parS S l J a Λ u).1 * ampY l J a Λ u φ + (parS S l J a Λ u).2 * psiL J a Λ u (fun _ => 1) φ) := by
  cases S with
  | low => simp only [Src.val, parS, vol_val]; ring
  | plain => simp only [Src.val, parS, vol_val]; rw [avgL_two v0 u]; ring
  | field =>
    simp only [Src.val, parS]
    have e : √√(lamL l J) * ∑ x ∈ Λ, vS a x * chiL J a φ x = volL a Λ * avgL l J a Λ φ := by
      have e : avgL l J a Λ φ = √√(lamL l J) * ((∑ x ∈ Λ, vS a x * chiL J a φ x) / volL a Λ) := rfl
      rw [e]; field_simp
    rw [mul_assoc, e, avgL_two v0 u]; field_simp

lemma avg_two {l J a : ℝ} {Λ : Finset Site} (v0 : volL a Λ ≠ 0) (A : Avg) (u φ : Site → ℝ) :
    A.val l J a Λ u φ = (parA A l J a Λ u).1 * ampY l J a Λ u φ + (parA A l J a Λ u).2 * psiL J a Λ u (fun _ => 1) φ := by
  cases A with
  | low => simp only [Avg.val, parA]; ring
  | plain => simp only [Avg.val, parA]; exact avgL_two v0 u φ

variable {k : ℕ}

lemma vec_two {l J a : ℝ} {Λ : Finset Site} (v0 : volL a Λ ≠ 0) (A : Avg) (S : Src) (u : Site → ℝ) (f : Fin k → R5 → ℝ) (φ : Site → ℝ) :
    vecT A l J a Λ u f φ = piP (par A S l J a Λ u) (vecU l J a Λ u (fc f) φ) := by
  refine Prod.ext (avg_two v0 A u φ) ?_
  ext i
  rfl

lemma th_two {l J a : ℝ} {Λ : Finset Site} (v0 : volL a Λ ≠ 0) (A : Avg) (S : Src) (h : ℝ) (u : Site → ℝ) (f : Fin k → R5 → ℝ) (φ : Site → ℝ) :
    S.val h l J a Λ u φ = thP h (par A S l J a Λ u) (vecU l J a Λ u (fc f) φ) := by
  unfold thP; rw [src_two v0 S h u φ]; rfl

/-- The model with a source, from the one without. -/
lemma gibbsS_eq {ρ : Measure ℝ} {K : Site → Site → ℝ} {V : Finset Site} (one : gibbsK ρ K V (fun _ => 1) = 1) (S F : (Site → ℝ) → ℝ) :
    gibbsS ρ K V S F = gibbsK ρ K V (fun φ => F φ * Real.exp (S φ)) / gibbsK ρ K V fun φ => Real.exp (S φ) := by
  unfold gibbsK at one ⊢
  unfold gibbsS
  set Z := ∫ φ : V → ℝ, Real.exp ((1 / 2) * ∑ x : V, ∑ y : V, K x y * φ x * φ y) ∂Measure.pi fun _ => ρ with hZ
  have Z0 : Z ≠ 0 := fun h => by rw [h, div_zero] at one; exact zero_ne_one one
  rw [div_div_div_cancel_right₀ Z0]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun φ => ?_); dsimp only; rw [add_comm, Real.exp_add]; ring
  · refine integral_congr_ae (ae_of_all _ fun φ => ?_); dsimp only; rw [add_comm, Real.exp_add]

/-- **The averages with a source, from the law without a source.** -/
lemma meanT_law {l b J a m : ℝ} {Λ : Finset Site} (v0 : volL a Λ ≠ 0) (A : Avg) (S : Src) (h : ℝ) (u : Site → ℝ) (f : Fin k → R5 → ℝ) {μ : ProbabilityMeasure (RE (k + 1))}
    (hμ : IsLawV l b J a m u (fc f) Λ μ) {G : RE k → ℝ} (hG : Measurable G) :
    meanT A S h l b J a m u f G Λ = (∫ z, G (piP (par A S l J a Λ u) z) * Real.exp (thP h (par A S l J a Λ u) z) ∂(μ : Measure (RE (k + 1)))) / ∫ z, Real.exp (thP h (par A S l J a Λ u) z) ∂(μ : Measure (RE (k + 1))) := by
  have mp : Measurable (piP (k := k) (par A S l J a Λ u)) := (piP_cont.comp (Continuous.prodMk_right _)).measurable
  have mt : Measurable (thP (k := k) h (par A S l J a Λ u)) := ((thP_cont h).comp (Continuous.prodMk_right _)).measurable
  have one : gibbsK (phiSpin l b) (siteK J a m) Λ (fun _ => 1) = 1 := by
    have := hμ (fun _ => 1) measurable_const
    unfold meanU at this
    rw [← this]; simp
  rw [hμ (fun z => G (piP (par A S l J a Λ u) z) * Real.exp (thP h (par A S l J a Λ u) z)) ((hG.comp mp).mul mt.exp), hμ (fun z => Real.exp (thP h (par A S l J a Λ u) z)) mt.exp]
  unfold meanT meanU
  rw [gibbsS_eq one]
  simp only [vec_two v0 A S u f, th_two v0 A S h u f]

/-- Exponential moments of an average with a nonnegative weight. -/
lemma exp_law {l b J a m : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (hm : m ≤ 2) {Λ : Finset Site} {u : Site → ℝ} (g : Fin k → R5 → ℝ) {μ : ProbabilityMeasure (RE k)}
    (hμ : IsLawV l b J a m u g Λ μ) {w : Site → ℝ} (w0 : ∀ x, 0 ≤ w x) {B : ℝ} (B0 : 0 ≤ B) {X : RE k → ℝ} (hX : Measurable X) (e : ∀ φ, X (vecU l J a Λ u g φ) = ampY l J a Λ w φ) :
    Integrable (fun z => Real.exp (B * |X z|)) (μ : Measure (RE k)) ∧ ∫ z, Real.exp (B * |X z|) ∂(μ : Measure (RE k)) ≤ 2 * Real.exp (B ^ 2 * sqU l b J a m w Λ) := by
  have q0 : 0 ≤ √√(lamL l J) / volL a Λ := div_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun x _ => by have := cf_pos a x; positivity)
  have h := site_exp (b := b) hl J0 a0 Λ (A := 2 - m) (by linarith) w0 (mul_nonneg B0 q0)
  have e2 := sqU_QM (b := b) (A := 2 - m) hl J0 a0 w Λ
  rw [sub_sub_cancel] at h e2
  have e1 : ∀ φ, Real.exp (B * (√√(lamL l J) / volL a Λ) * |Lf J a Λ w φ|) = Real.exp (B * |X (vecU l J a Λ u g φ)|) := fun φ => by
    rw [e, ampY_Lf, abs_mul, abs_of_nonneg q0, mul_assoc]
  have e3 : (B * (√√(lamL l J) / volL a Λ)) ^ 2 * gibbsK (phiSpin l b) (siteK J a m) Λ (fun φ => Lf J a Λ w φ ^ 2) = B ^ 2 * sqU l b J a m w Λ := by
    rw [e2]; unfold QM; rw [sub_sub_cancel, mul_pow, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
  simp only [e1, e3] at h
  have k := hμ (fun z => Real.exp (B * |X z|)) (by fun_prop)
  unfold meanU at k
  rw [← k] at h
  refine ⟨?_, h.2⟩
  by_contra ni
  rw [integral_undef ni] at h
  linarith [h.1]

lemma avg_amp (l J a : ℝ) (Λ : Finset Site) (φ : Site → ℝ) : avgL l J a Λ φ = ampY l J a Λ (fun _ => 1) φ := by rw [avgL_Lf, ampY_Lf]

/-- **The bound for uniform integrability.** -/
lemma src_bd {l b J a m : ℝ} (hl : 0 < l) (J0 : 0 < J) (a0 : 0 < a) (hm : m ≤ 2) {Λ : Finset Site} (v0 : 0 < volL a Λ) (v1 : volL a Λ ≤ I4 + 1) {u : Site → ℝ} (u0 : ∀ x, 0 ≤ u x) (f : Fin k → R5 → ℝ) {μ : ProbabilityMeasure (RE (k + 1))}
    (hμ : IsLawV l b J a m u (fc f) Λ μ) (A : Avg) (S : Src) (h : ℝ) {K : ℝ} (h1 : sqL l b J a m Λ ≤ K) (h2 : sqU l b J a m u Λ ≤ K) (G : BoundedContinuousFunction (RE k) ℝ) :
    Integrable (fun z => (G (piP (par A S l J a Λ u) z) * Real.exp (thP h (par A S l J a Λ u) z)) ^ 2) (μ : Measure (RE (k + 1))) ∧
    ∫ z, (G (piP (par A S l J a Λ u) z) * Real.exp (thP h (par A S l J a Λ u) z)) ^ 2 ∂(μ : Measure (RE (k + 1))) ≤ ‖G‖ ^ 2 * (2 * Real.exp ((2 * |h| * (I4 + 1)) ^ 2 * K)) := by
  have I0 := I4_pos
  set B := 2 * |h| * (I4 + 1) with hB
  have B0 : 0 ≤ B := by positivity
  have mp : Measurable (piP (k := k) (par A S l J a Λ u)) := (piP_cont.comp (Continuous.prodMk_right _)).measurable
  have mt : Measurable (thP (k := k) h (par A S l J a Λ u)) := ((thP_cont h).comp (Continuous.prodMk_right _)).measurable
  -- one function that bounds the source
  have key : ∃ X : RE (k + 1) → ℝ, (∀ z, 2 * thP h (par A S l J a Λ u) z ≤ B * |X z|) ∧ Integrable (fun z => Real.exp (B * |X z|)) (μ : Measure (RE (k + 1))) ∧
      ∫ z, Real.exp (B * |X z|) ∂(μ : Measure (RE (k + 1))) ≤ 2 * Real.exp (B ^ 2 * K) := by
    have fin : ∀ {c x : ℝ}, 0 ≤ c → c ≤ I4 + 1 → 2 * (h * (c * x)) ≤ B * |x| := fun {c x} c0 c1 => by
      calc 2 * (h * (c * x)) ≤ |2 * (h * (c * x))| := le_abs_self _
        _ = 2 * |h| * c * |x| := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg c0, abs_two]; ring
        _ ≤ _ := by rw [hB]; gcongr
    have up : ∀ {x : ℝ}, x ≤ K → 2 * Real.exp (B ^ 2 * x) ≤ 2 * Real.exp (B ^ 2 * K) := fun {x} hx => by gcongr
    have pl : ∀ φ, cU a Λ u * (vecU l J a Λ u (fc f) φ).1 + √√(lamL l J) / volL a Λ * (vecU l J a Λ u (fc f) φ).2 0 = ampY l J a Λ (fun _ => 1) φ := fun φ => by
      rw [← avg_amp, avgL_two v0.ne' u φ]; rfl
    have sq1 : sqU l b J a m (fun _ => 1) Λ = sqL l b J a m Λ := by unfold sqU sqL; simp only [avg_amp]
    have P := exp_law hl J0 a0 hm (fc f) hμ (w := fun _ => 1) (fun _ => zero_le_one) B0 (X := fun z => cU a Λ u * z.1 + √√(lamL l J) / volL a Λ * z.2 0) (by fun_prop) pl
    rw [sq1] at P
    cases S with
    | low =>
      have L := exp_law hl J0 a0 hm (fc f) hμ (w := u) u0 B0 (X := fun z => z.1) (by fun_prop) fun φ => rfl
      refine ⟨fun z => z.1, fun z => ?_, L.1, L.2.trans (up h2)⟩
      have : thP h (par A .low l J a Λ u) z = h * (I4 * z.1) := by simp only [thP, par, parS]; ring
      rw [this]; exact fin I0.le (by linarith)
    | plain =>
      refine ⟨_, fun z => ?_, P.1, P.2.trans (up h1)⟩
      have : thP h (par A .plain l J a Λ u) z = h * (I4 * (cU a Λ u * z.1 + √√(lamL l J) / volL a Λ * z.2 0)) := by simp only [thP, par, parS]; ring
      rw [this]; exact fin I0.le (by linarith)
    | field =>
      refine ⟨_, fun z => ?_, P.1, P.2.trans (up h1)⟩
      have : thP h (par A .field l J a Λ u) z = h * (volL a Λ * (cU a Λ u * z.1 + √√(lamL l J) / volL a Λ * z.2 0)) := by simp only [thP, par, parS]; field_simp
      rw [this]; exact fin v0.le v1
  obtain ⟨X, x1, x2, x3⟩ := key
  have pt : ∀ z, (G (piP (par A S l J a Λ u) z) * Real.exp (thP h (par A S l J a Λ u) z)) ^ 2 ≤ ‖G‖ ^ 2 * Real.exp (B * |X z|) := fun z => by
    rw [mul_pow, ← Real.exp_natCast_mul]
    refine mul_le_mul ?_ (Real.exp_le_exp.2 (by push_cast; exact x1 z)) (Real.exp_pos _).le (sq_nonneg _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (G.norm_coe_le_norm _) 2
  have i : Integrable (fun z => (G (piP (par A S l J a Λ u) z) * Real.exp (thP h (par A S l J a Λ u) z)) ^ 2) (μ : Measure (RE (k + 1))) := by
    refine (x2.const_mul (‖G‖ ^ 2)).mono' (((G.continuous.measurable.comp mp).mul mt.exp).pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pt z
  refine ⟨i, (integral_mono i (x2.const_mul (‖G‖ ^ 2)) pt).trans ?_⟩
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left x3 (sq_nonneg _)

end FlatTriviality
