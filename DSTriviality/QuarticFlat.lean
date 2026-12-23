import DSTriviality.QuarticBare

/-!
# From hypothesis (P) to the reference models

Hypothesis (P) of Theorem 6 says that the critical propagator `G₀` of the weakly coupled flat model is `(1 + r) C` with `|r| ≤ K λ`, where `C` is the
free massless lattice propagator.  In a finite box `G₀` is smaller near the boundary.  `Flat` contains what is used of this: `G₀ ≤ (1 + K λ) C`
everywhere, and `∑ m |G₀ - C| ≤ η` with `∑ m η ≤ d V`.  It contains also the facts about the *free* propagator `C` alone: symmetry, row sums, the
threefold product and the spectral gap.  `Flat.ref` derives from this all hypotheses on the interacting reference propagator.
`flat_quartic_law` and `flat_quartic_law_bare` are the theorem under these hypotheses.
-/

open Filter Topology Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Propagator

universe u

/-- A finite lattice `φ⁴` system whose critical propagator is close to a free propagator `C`. -/
structure Flat (B κ V1 V2 K : ℝ) where
  ι : Type u
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  m : ι → ℝ
  J : Matrix ι ι ℝ
  b : ι → ℝ
  lam : ℝ
  hm : ∀ x, 0 < m x
  hJ : EntryNonneg J
  sJ : J.IsSymm
  hl : 0 < lam
  hl1 : lam ≤ 1
  /-- the free propagator -/
  C : ι → ι → ℝ
  C0 : ∀ x y, 0 ≤ C x y
  sC : ∀ x y, C x y = C y x
  /-- errors of the row sums of `C` -/
  ρ : ι → ℝ
  e : ℝ
  e0 : 0 ≤ e
  up : ∀ x, ∑ z, m z * C x z ≤ (1 + e) / 2
  row : ∀ x, |2 * ∑ z, m z * C x z - 1| ≤ ρ x
  small : ∑ x, m x * ρ x ≤ e * ∑ x, m x
  three : ∀ x y, Propagator.cmp m C (Propagator.cmp m C C) x y ≤ B
  gap : ∀ f : ι → ℝ, ∑ x, m x * |f x - (∑ z, m z * f z) / ∑ z, m z|
    ≤ κ * (∑ x, m x * |f x - 2 * ∑ z, m z * (C x z * f z)| + ∑ x, m x * (ρ x * |f x|))
  /-- (P), upper bound -/
  P : ∀ x y, S2 (fun x => lam * m x) b J x y ≤ (1 + K * lam) * C x y
  /-- (P), in the mean -/
  η : ι → ℝ
  d : ℝ
  d0 : 0 ≤ d
  P' : ∀ x, ∑ z, m z * |S2 (fun x => lam * m x) b J x z - C x z| ≤ η x
  Pd : ∑ x, m x * η x ≤ d * ∑ x, m x
  /-- the errors are small -/
  sm : e + K * lam * (1 + e) + 2 * d ≤ 1
  vol1 : V1 ≤ ∑ x, m x
  vol2 : ∑ x, m x ≤ V2

attribute [instance] Flat.fin Flat.dec

namespace Flat
variable {B κ V1 V2 K : ℝ} (F : Flat.{u} B κ V1 V2 K)

/-- The critical propagator. -/
noncomputable def G0 : F.ι → F.ι → ℝ := S2 (fun x => F.lam * F.m x) F.b F.J

lemma hl' (x : F.ι) : 0 < F.lam * F.m x := mul_pos F.hl (F.hm x)

lemma G00 (x y : F.ι) : 0 ≤ F.G0 x y := griffiths F.hl' F.hJ ((Pos.coord x).mul (.coord y)) ((Tame.coord x).mul (.coord y))

lemma Gs (x y : F.ι) : F.G0 x y = F.G0 y x := by unfold G0 S2; congr 1; ext φ; ring

lemma Kl (K0 : 0 ≤ K) : 0 ≤ K * F.lam ∧ K * F.lam ≤ 1 := by
  have h : 0 ≤ K * F.lam := mul_nonneg K0 F.hl.le
  refine ⟨h, ?_⟩
  have := F.sm; have := F.e0; have := F.d0; have := mul_nonneg h F.e0
  linarith

lemma cmp_le {f f' g g' : F.ι → F.ι → ℝ} (h0 : ∀ x y, 0 ≤ f x y) (h0' : ∀ x y, 0 ≤ g x y) (hf : ∀ x y, f x y ≤ f' x y)
    (hg : ∀ x y, g x y ≤ g' x y) (x y : F.ι) : Propagator.cmp F.m f g x y ≤ Propagator.cmp F.m f' g' x y :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul (hf x z) (hg z y) (h0' z y) ((h0 x z).trans (hf x z))) (F.hm z).le

lemma cmp_scale (a c : ℝ) (f g : F.ι → F.ι → ℝ) (x y : F.ι) :
    Propagator.cmp F.m (fun x y => a * f x y) (fun x y => c * g x y) x y = a * c * Propagator.cmp F.m f g x y := by
  unfold Propagator.cmp; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma cmp0 {f g : F.ι → F.ι → ℝ} (hf : ∀ x y, 0 ≤ f x y) (hg : ∀ x y, 0 ≤ g x y) (x y : F.ι) : 0 ≤ Propagator.cmp F.m f g x y :=
  sum_nonneg fun z _ => mul_nonneg (F.hm z).le (mul_nonneg (hf x z) (hg z y))

lemma two_le (x y : F.ι) : Propagator.cmp F.m F.G0 F.G0 x y ≤ (1 + K * F.lam) ^ 2 * Propagator.cmp F.m F.C F.C x y :=
  (F.cmp_le F.G00 F.G00 F.P F.P x y).trans_eq (by rw [F.cmp_scale]; ring)

/-- **All hypotheses on the interacting reference propagator follow.** -/
noncomputable def ref (K0 : 0 ≤ K) (k0 : 0 ≤ κ) : Ref.{u} (8 * B) κ V1 V2 where
  ι := F.ι
  fin := F.fin
  dec := F.dec
  m := F.m
  J := F.J
  b := F.b
  lam := F.lam
  e := F.e + K * F.lam * (1 + F.e) + 2 * F.d
  hm := F.hm
  hJ := F.hJ
  sJ := F.sJ
  hl := F.hl
  hl1 := F.hl1
  ρ := fun x => F.ρ x + 2 * F.η x
  e0 := by have := F.e0; have := F.d0; have := (F.Kl K0).1; positivity
  e1 := F.sm
  up := fun x => by
    have h := F.Kl K0
    calc _ ≤ ∑ z, F.m z * ((1 + K * F.lam) * F.C x z) := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (F.P x z) (F.hm z).le
      _ = (1 + K * F.lam) * ∑ z, F.m z * F.C x z := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ (1 + K * F.lam) * ((1 + F.e) / 2) := mul_le_mul_of_nonneg_left (F.up x) (by linarith)
      _ ≤ _ := by have := F.d0; linarith
  row := fun x => by
    have e : 2 * ∑ z, F.m z * S2 (fun x => F.lam * F.m x) F.b F.J x z - 1
        = (2 * ∑ z, F.m z * F.C x z - 1) + 2 * ∑ z, F.m z * (S2 (fun x => F.lam * F.m x) F.b F.J x z - F.C x z) := by
      simp only [mul_sub, sum_sub_distrib]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (F.row x) ?_)
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (F.P' x))) zero_le_two
    exact sum_congr rfl fun z _ => by rw [abs_mul, abs_of_pos (F.hm z)]
  small := by
    have h := F.Kl K0
    have V0 : 0 ≤ ∑ x, F.m x := sum_nonneg fun x _ => (F.hm x).le
    have e : ∑ x, F.m x * (F.ρ x + 2 * F.η x) = ∑ x, F.m x * F.ρ x + 2 * ∑ x, F.m x * F.η x := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e]
    have := F.small; have := F.Pd; have := F.e0
    have : 0 ≤ K * F.lam * (1 + F.e) * ∑ x, F.m x := by have := h.1; positivity
    linarith
  three := fun x y => by
    have h := F.Kl K0
    have t0 : 0 ≤ Propagator.cmp F.m F.C (Propagator.cmp F.m F.C F.C) x y := F.cmp0 F.C0 (F.cmp0 F.C0 F.C0) x y
    calc Propagator.cmp F.m F.G0 (Propagator.cmp F.m F.G0 F.G0) x y
        ≤ Propagator.cmp F.m (fun x y => (1 + K * F.lam) * F.C x y) (fun x y => (1 + K * F.lam) ^ 2 * Propagator.cmp F.m F.C F.C x y) x y :=
          F.cmp_le F.G00 (F.cmp0 F.G00 F.G00) F.P F.two_le x y
      _ = (1 + K * F.lam) ^ 3 * Propagator.cmp F.m F.C (Propagator.cmp F.m F.C F.C) x y := by rw [F.cmp_scale]; ring
      _ ≤ 2 ^ 3 * Propagator.cmp F.m F.C (Propagator.cmp F.m F.C F.C) x y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 3) t0
      _ ≤ _ := by have := F.three x y; linarith
  gap := fun f => by
    refine (F.gap f).trans (mul_le_mul_of_nonneg_left ?_ k0)
    -- the change of `2 C f`
    have a1 : ∀ x, |f x - 2 * ∑ z, F.m z * (F.C x z * f z)| ≤ |f x - 2 * ∑ z, F.m z * (F.G0 x z * f z)|
        + 2 * ∑ z, F.m z * (|F.G0 x z - F.C x z| * |f z|) := fun x => by
      have e : f x - 2 * ∑ z, F.m z * (F.C x z * f z) = (f x - 2 * ∑ z, F.m z * (F.G0 x z * f z))
          + 2 * ∑ z, F.m z * ((F.G0 x z - F.C x z) * f z) := by
        simp only [sub_mul, mul_sub, sum_sub_distrib]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) zero_le_two
      exact sum_congr rfl fun z _ => by rw [abs_mul, abs_mul, abs_of_pos (F.hm z)]
    have a2 : ∑ x, F.m x * (2 * ∑ z, F.m z * (|F.G0 x z - F.C x z| * |f z|)) ≤ ∑ z, F.m z * (2 * F.η z * |f z|) := by
      have e : ∑ x, F.m x * (2 * ∑ z, F.m z * (|F.G0 x z - F.C x z| * |f z|))
          = ∑ z, F.m z * (2 * (∑ x, F.m x * |F.G0 z x - F.C z x|) * |f z|) := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by rw [F.Gs x z, F.sC x z]; ring
      rw [e]
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (F.hm z).le
      exact mul_le_mul_of_nonneg_left (F.P' z) zero_le_two
    have a3 : ∑ x, F.m x * |f x - 2 * ∑ z, F.m z * (F.C x z * f z)| ≤ ∑ x, F.m x * |f x - 2 * ∑ z, F.m z * (F.G0 x z * f z)|
        + ∑ x, F.m x * (2 * ∑ z, F.m z * (|F.G0 x z - F.C x z| * |f z|)) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun x _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (a1 x) (F.hm x).le
    have a4 : ∑ x, F.m x * ((F.ρ x + 2 * F.η x) * |f x|) = ∑ x, F.m x * (F.ρ x * |f x|) + ∑ z, F.m z * (2 * F.η z * |f z|) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    change _ ≤ ∑ x, F.m x * |f x - 2 * ∑ z, F.m z * (F.G0 x z * f z)| + ∑ x, F.m x * ((F.ρ x + 2 * F.η x) * |f x|)
    rw [a4]; linarith
  vol1 := F.vol1
  vol2 := F.vol2

lemma Qq_le (K0 : 0 ≤ K) : 0 ≤ Qq F.m F.G0 ∧ Qq F.m F.G0 ≤ 4 * Qq F.m F.C := by
  have h := F.Kl K0
  refine ⟨sum_nonneg fun w _ => mul_nonneg (F.hm w).le (F.cmp0 F.G00 F.G00 w w), ?_⟩
  unfold Qq; rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  have c0 := F.cmp0 F.C0 F.C0 w w
  have h1 : (1 + K * F.lam) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 := (F.two_le w w).trans (mul_le_mul_of_nonneg_right h1 c0)
  calc _ ≤ F.m w * (2 ^ 2 * Propagator.cmp F.m F.C F.C w w) := mul_le_mul_of_nonneg_left h2 (F.hm w).le
    _ = _ := by ring

lemma Q2_le (K0 : 0 ≤ K) : 0 ≤ Q2 F.m F.G0 ∧ Q2 F.m F.G0 ≤ 16 * Q2 F.m F.C := by
  have h := F.Kl K0
  refine ⟨sum_nonneg fun w _ => mul_nonneg (F.hm w).le (sq_nonneg _), ?_⟩
  unfold Q2; rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  have c0 := F.cmp0 F.C0 F.C0 w w
  have h1 : (1 + K * F.lam) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 := pow_le_pow_left₀ (F.cmp0 F.G00 F.G00 w w) ((F.two_le w w).trans (mul_le_mul_of_nonneg_right h1 c0)) 2
  calc _ ≤ F.m w * (2 ^ 2 * Propagator.cmp F.m F.C F.C w w) ^ 2 := mul_le_mul_of_nonneg_left h2 (F.hm w).le
    _ = _ := by ring

/-- The volume. -/
noncomputable def V : ℝ := ∑ x, F.m x

end Flat

section seq
variable {B κ V1 V2 V K : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) (K0 : 0 ≤ K) (F : ℕ → Flat.{u} B κ V1 V2 K)
  (h1 : Tendsto (fun n => (F n).lam) atTop (𝓝 0)) (h2 : Tendsto (fun n => (F n).lam * Qq (F n).m (F n).C) atTop (𝓝 0))
  (h3 : Tendsto (fun n => (F n).e) atTop (𝓝 0)) (h3' : Tendsto (fun n => (F n).d) atTop (𝓝 0))
  (h4 : Tendsto (fun n => (F n).lam ^ 2 * Q2 (F n).m (F n).C) atTop (𝓝 0)) (hV : Tendsto (fun n => (F n).V) atTop (𝓝 V))
  (cjn : ∀ n, ∀ a, 0 ≤ a → a ≤ 5 / 2 → CJN (fun x => (F n).lam * (F n).m x) (F n).b ((F n).J + Matrix.diagonal fun x => a * (F n).m x))
include h1 h2 h3 h3' h4

lemma flat_lims (k0 : 0 ≤ κ) (K0 : 0 ≤ K) : Tendsto (fun n => ((F n).ref K0 k0).lam * Qq ((F n).ref K0 k0).m ((F n).ref K0 k0).G0) atTop (𝓝 0)
    ∧ Tendsto (fun n => ((F n).ref K0 k0).e) atTop (𝓝 0)
    ∧ Tendsto (fun n => ((F n).ref K0 k0).lam ^ 2 * Q2 ((F n).ref K0 k0).m ((F n).ref K0 k0).G0) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have z : Tendsto (fun n => 4 * ((F n).lam * Qq (F n).m (F n).C)) atTop (𝓝 0) := by simpa using h2.const_mul 4
    refine squeeze_zero (fun n => mul_nonneg (F n).hl.le ((F n).Qq_le K0).1) (fun n => ?_) z
    exact (mul_le_mul_of_nonneg_left ((F n).Qq_le K0).2 (F n).hl.le).trans_eq (by ring)
  · have := (h3.add ((h1.const_mul K).mul (h3.const_add 1))).add (h3'.const_mul 2)
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  · have z : Tendsto (fun n => 16 * ((F n).lam ^ 2 * Q2 (F n).m (F n).C)) atTop (𝓝 0) := by simpa using h4.const_mul 16
    refine squeeze_zero (fun n => mul_nonneg (sq_nonneg _) ((F n).Q2_le K0).1) (fun n => ?_) z
    exact (mul_le_mul_of_nonneg_left ((F n).Q2_le K0).2 (sq_nonneg _)).trans_eq (by change (F n).lam ^ 2 * _ = _; ring)

omit h2 h4 in
lemma flat_lims' (k0 : 0 ≤ κ) (K0 : 0 ≤ K) (h5 : Tendsto (fun n => √(F n).lam * Qq (F n).m (F n).C) atTop (𝓝 0))
    (h6 : Tendsto (fun n => (F n).e / √(F n).lam) atTop (𝓝 0)) (h6' : Tendsto (fun n => (F n).d / √(F n).lam) atTop (𝓝 0)) :
    Tendsto (fun n => √((F n).ref K0 k0).lam * Qq ((F n).ref K0 k0).m ((F n).ref K0 k0).G0) atTop (𝓝 0)
    ∧ Tendsto (fun n => ((F n).ref K0 k0).e / √((F n).ref K0 k0).lam) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => √(F n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  constructor
  · have z : Tendsto (fun n => 4 * (√(F n).lam * Qq (F n).m (F n).C)) atTop (𝓝 0) := by simpa using h5.const_mul 4
    refine squeeze_zero (fun n => mul_nonneg (Real.sqrt_nonneg _) ((F n).Qq_le K0).1) (fun n => ?_) z
    exact (mul_le_mul_of_nonneg_left ((F n).Qq_le K0).2 (Real.sqrt_nonneg _)).trans_eq (by change √(F n).lam * _ = _; ring)
  · have := (h6.add ((hr.const_mul K).mul (h3.const_add 1))).add (h6'.const_mul 2)
    simp only [mul_zero, zero_mul, add_zero] at this
    refine this.congr fun n => ?_
    have r0 : 0 < √(F n).lam := Real.sqrt_pos.2 (F n).hl
    have rr : √(F n).lam ^ 2 = (F n).lam := Real.sq_sqrt (F n).hl.le
    change _ = ((F n).e + K * (F n).lam * (1 + (F n).e) + 2 * (F n).d) / √(F n).lam
    have e1 : (F n).e / √(F n).lam + K * √(F n).lam * (1 + (F n).e) + 2 * ((F n).d / √(F n).lam)
        = ((F n).e + K * √(F n).lam ^ 2 * (1 + (F n).e) + 2 * (F n).d) / √(F n).lam := by field_simp
    rw [e1, rr]

include B0 hV1 hV cjn

/-- **Theorem 6 under (P)**, for finite lattices: parts (i), (ii), and the bare mass of (iii). -/
theorem flat_quartic_law {S : ℝ} (S0 : 0 < S) : ∃ (a : ℕ → ℝ) (c : ℝ), (∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ 5 / 2 ∧ ((F n).ref K0 k0).s (a n) = S)
    ∧ qav V c (fun y => y ^ 2) = S
    ∧ Tendsto (fun n => ((F n).ref K0 k0).varX (a n)) atTop (𝓝 0)
    ∧ (∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → ∀ C g, Model.Gr f C g →
        Tendsto (fun n => ((F n).ref K0 k0).evY (a n - θ * √(F n).lam) f) atTop (𝓝 (qav V (c + θ * V) f)))
    ∧ (Tendsto (fun n => √(F n).lam * Qq (F n).m (F n).C) atTop (𝓝 0) → Tendsto (fun n => (F n).e / √(F n).lam) atTop (𝓝 0) →
        Tendsto (fun n => (F n).d / √(F n).lam) atTop (𝓝 0) → Tendsto (fun n => (2 - a n) / √(F n).lam) atTop (𝓝 (c / V))) := by
  obtain ⟨l2, l3, l4⟩ := flat_lims F h1 h2 h3 h3' h4 k0 K0
  obtain ⟨a, c, p1, p2, p3, p4, p5⟩ := quartic_law (by positivity) k0 hV1 (fun n => (F n).ref K0 k0) h1 l2 l3 l4 hV cjn S0
  refine ⟨a, c, p1, p2, p3, p4, fun h5 h6 h6' => ?_⟩
  obtain ⟨q1, q2⟩ := flat_lims' F h1 h3 h3' k0 K0 h5 h6 h6'
  exact p5 q1 q2

/-- **Theorem 6 (iii) under (P)**, for finite lattices: the law at a fixed bare `κ`. -/
theorem flat_quartic_law_bare (h5 : Tendsto (fun n => √(F n).lam * Qq (F n).m (F n).C) atTop (𝓝 0))
    (h6 : Tendsto (fun n => (F n).e / √(F n).lam) atTop (𝓝 0)) (h6' : Tendsto (fun n => (F n).d / √(F n).lam) atTop (𝓝 0))
    (k : ℝ) {f : ℝ → ℝ} (cf : Continuous f) {C g : ℝ} (hf : Model.Gr f C g) :
    Tendsto (fun n => ((F n).ref K0 k0).evY (2 - k * √(F n).lam) f) atTop (𝓝 (qav V (k * V) f)) := by
  obtain ⟨l2, l3, l4⟩ := flat_lims F h1 h2 h3 h3' h4 k0 K0
  obtain ⟨q1, q2⟩ := flat_lims' F h1 h3 h3' k0 K0 h5 h6 h6'
  exact quartic_law_bare (by positivity) k0 hV1 (fun n => (F n).ref K0 k0) h1 l2 l3 l4 hV cjn q1 q2 k cf hf

end seq

end DSTriviality.PhiFour
