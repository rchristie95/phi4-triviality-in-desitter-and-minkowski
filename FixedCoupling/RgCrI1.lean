import DSTriviality.InfraBound
/-!
# Gaussian domination, one reflection with sources on all bonds

`crI_rp`: `2 ∫ u(a,f) v(b,f) K(a-b-g) ≤ ∫ u(a,f) u(b,f) K(a-b) + ∫ v(a,f) v(b,f) K(a-b)` with the Gaussian kernel `K`, for every finite single-site measure.
-/
open Finset MeasureTheory Filter Topology
open DSTriviality.Spin
namespace Rg

set_option linter.unusedSectionVars false

/-- Products of bounded measurable functions. -/
lemma crI_I3 {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (a b c : Y → ℝ) (ma : Measurable a) (mb : Measurable b) (mc : Measurable c)
    (ha : ∀ y, |a y| ≤ 1) (hb : ∀ y, |b y| ≤ 1) (hc : ∀ y, |c y| ≤ 1) : Integrable (fun y => a y * b y * c y) μ :=
  Integrable.of_bound (C := 1) ((ma.mul mb).mul mc).aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (ha y) (abs_nonneg _) (hb y)) (abs_nonneg _) (hc y))

lemma crI_int4 {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {a b c d : Y → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) :
    ∫ y, (a y + b y - (c y + d y)) ∂μ = ∫ y, a y ∂μ + ∫ y, b y ∂μ - (∫ y, c y ∂μ + ∫ y, d y ∂μ) := by
  rw [← integral_add ha hb, ← integral_add hc hd]
  exact integral_sub (ha.add hb) (hc.add hd)

section
variable {A F B : Type*} [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F] [Fintype B] {ρ : Measure ℝ}

/-- The Gaussian kernel. -/
noncomputable def crI_K (r : B → ℝ) : ℝ := Real.exp (-(1 / 2 * ∑ b, r b ^ 2))

lemma crI_K_le (r : B → ℝ) : |crI_K r| ≤ 1 := by
  unfold crI_K
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (by norm_num) (sum_nonneg fun b _ => sq_nonneg _)

lemma crI_K_meas : Measurable (crI_K : (B → ℝ) → ℝ) := by unfold crI_K; fun_prop

/-- Exchange of the two sides. -/
lemma crI_swap [IsFiniteMeasure ρ] (G : (A → ℝ) → (A → ℝ) → (F → ℝ) → ℝ) :
    ∫ φ, G (lf φ) (rt φ) (md φ) ∂free ((A ⊕ A) ⊕ F) ρ = ∫ φ, G (rt φ) (lf φ) (md φ) ∂free ((A ⊕ A) ⊕ F) ρ := by
  let e : (A ⊕ A) ⊕ F ≃ (A ⊕ A) ⊕ F := Equiv.sumCongr (Equiv.sumComm A A) (Equiv.refl F)
  have m := measurePreserving_piCongrLeft (fun _ : (A ⊕ A) ⊕ F => ρ) e
  have h := m.integral_comp' (g := fun φ => G (lf φ) (rt φ) (md φ))
  unfold free
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  have k : ∀ i, MeasurableEquiv.piCongrLeft (fun _ : (A ⊕ A) ⊕ F => ℝ) e φ (e i) = φ i := fun i => Equiv.piCongrLeft_apply_apply _ _ _ _
  have k1 : lf (MeasurableEquiv.piCongrLeft (fun _ : (A ⊕ A) ⊕ F => ℝ) e φ) = rt φ := funext fun x => k (.inl (.inr x))
  have k2 : rt (MeasurableEquiv.piCongrLeft (fun _ : (A ⊕ A) ⊕ F => ℝ) e φ) = lf φ := funext fun x => k (.inl (.inl x))
  have k3 : md (MeasurableEquiv.piCongrLeft (fun _ : (A ⊕ A) ⊕ F => ℝ) e φ) = md φ := funext fun x => k (.inr x)
  dsimp only
  rw [k1, k2, k3]

variable {u v : (A → ℝ) → (F → ℝ) → ℝ}

theorem crI_rp [IsFiniteMeasure ρ] (mu : Measurable fun q : (A → ℝ) × (F → ℝ) => u q.1 q.2) (mv : Measurable fun q : (A → ℝ) × (F → ℝ) => v q.1 q.2)
    (bu : ∀ a f, |u a f| ≤ 1) (bv : ∀ a f, |v a f| ≤ 1) (p : B → A) (g : B → ℝ) :
    2 * ∫ φ, u (lf φ) (md φ) * v (rt φ) (md φ) * crI_K (fun b => lf φ (p b) - rt φ (p b) - g b) ∂free ((A ⊕ A) ⊕ F) ρ ≤
      ∫ φ, u (lf φ) (md φ) * u (rt φ) (md φ) * crI_K (fun b => lf φ (p b) - rt φ (p b)) ∂free ((A ⊕ A) ⊕ F) ρ +
      ∫ φ, v (lf φ) (md φ) * v (rt φ) (md φ) * crI_K (fun b => lf φ (p b) - rt φ (p b)) ∂free ((A ⊕ A) ⊕ F) ρ := by
  classical
  have ml : Measurable fun φ : ((A ⊕ A) ⊕ F → ℝ) => lf φ := by unfold lf; fun_prop
  have mr : Measurable fun φ : ((A ⊕ A) ⊕ F → ℝ) => rt φ := by unfold rt; fun_prop
  have mm : Measurable fun φ : ((A ⊕ A) ⊕ F → ℝ) => md φ := by unfold md; fun_prop
  have ul : Measurable fun φ : ((A ⊕ A) ⊕ F → ℝ) => u (lf φ) (md φ) := mu.comp (ml.prodMk mm)
  have ur : Measurable fun φ : ((A ⊕ A) ⊕ F → ℝ) => u (rt φ) (md φ) := mu.comp (mr.prodMk mm)
  have vl : Measurable fun φ : ((A ⊕ A) ⊕ F → ℝ) => v (lf φ) (md φ) := mv.comp (ml.prodMk mm)
  have vr : Measurable fun φ : ((A ⊕ A) ⊕ F → ℝ) => v (rt φ) (md φ) := mv.comp (mr.prodMk mm)
  -- the phase
  let c : (A → ℝ) → (B → ℝ) → ℝ := fun a k => ∑ b, a (p b) * k b
  let w : (B → ℝ) → ℝ := fun k => ∑ b, g b * k b
  have mc : Measurable fun q : (A → ℝ) × (B → ℝ) => c q.1 q.2 := by unfold c; fun_prop
  have mw : Measurable w := by unfold w; fun_prop
  have cl : Measurable fun q : ((A ⊕ A) ⊕ F → ℝ) × (B → ℝ) => c (lf q.1) q.2 := mc.comp ((ml.comp measurable_fst).prodMk measurable_snd)
  have cr : Measurable fun q : ((A ⊕ A) ⊕ F → ℝ) × (B → ℝ) => c (rt q.1) q.2 := mc.comp ((mr.comp measurable_fst).prodMk measurable_snd)
  have G1 : ∀ a b : A → ℝ, ∫ k, Real.cos (c a k - c b k) ∂gm B = crI_K fun i => a (p i) - b (p i) := fun a b => by
    unfold crI_K; rw [← gm_cos]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [c, ← sum_sub_distrib, sub_mul]
  have G2 : ∀ a b : A → ℝ, ∫ k, Real.cos (c a k - c b k - w k) ∂gm B = crI_K fun i => a (p i) - b (p i) - g i := fun a b => by
    unfold crI_K; rw [← gm_cos]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [c, w, ← sum_sub_distrib, sub_mul]
  let D : ((A ⊕ A) ⊕ F → ℝ) × (B → ℝ) → ℝ := fun q =>
    u (lf q.1) (md q.1) * u (rt q.1) (md q.1) * Real.cos (c (lf q.1) q.2 - c (rt q.1) q.2) +
    v (lf q.1) (md q.1) * v (rt q.1) (md q.1) * Real.cos (c (lf q.1) q.2 - c (rt q.1) q.2) -
    (u (lf q.1) (md q.1) * v (rt q.1) (md q.1) * Real.cos (c (lf q.1) q.2 - c (rt q.1) q.2 - w q.2) +
     v (lf q.1) (md q.1) * u (rt q.1) (md q.1) * Real.cos (c (rt q.1) q.2 - c (lf q.1) q.2 - w q.2))
  have cb := Real.abs_cos_le_one
  have mf : Measurable (Prod.fst : ((A ⊕ A) ⊕ F → ℝ) × (B → ℝ) → ((A ⊕ A) ⊕ F → ℝ)) := measurable_fst
  have ID : Integrable D ((free ((A ⊕ A) ⊕ F) ρ).prod (gm B)) := by
    refine ((crI_I3 _ _ _ _ (ul.comp mf) (ur.comp mf) (Real.measurable_cos.comp (cl.sub cr)) (fun _ => bu _ _) (fun _ => bu _ _) fun _ => cb _).add
      (crI_I3 _ _ _ _ (vl.comp mf) (vr.comp mf) (Real.measurable_cos.comp (cl.sub cr)) (fun _ => bv _ _) (fun _ => bv _ _) fun _ => cb _)).sub
      ((crI_I3 _ _ _ _ (ul.comp mf) (vr.comp mf) (Real.measurable_cos.comp ((cl.sub cr).sub (mw.comp measurable_snd))) (fun _ => bu _ _) (fun _ => bv _ _) fun _ => cb _).add
      (crI_I3 _ _ _ _ (vl.comp mf) (ur.comp mf) (Real.measurable_cos.comp ((cr.sub cl).sub (mw.comp measurable_snd))) (fun _ => bv _ _) (fun _ => bu _ _) fun _ => cb _))
  -- positivity for fixed `k`
  have pos : 0 ≤ ∫ k, ∫ φ, D (φ, k) ∂free ((A ⊕ A) ⊕ F) ρ ∂gm B := by
    refine integral_nonneg fun k => ?_
    let u1 : (A → ℝ) → (F → ℝ) → ℝ := fun a f => u a f * Real.cos (c a k) - v a f * Real.cos (c a k + w k)
    let u2 : (A → ℝ) → (F → ℝ) → ℝ := fun a f => u a f * Real.sin (c a k) - v a f * Real.sin (c a k + w k)
    have e : ∀ φ : ((A ⊕ A) ⊕ F → ℝ), D (φ, k) = u1 (lf φ) (md φ) * u1 (rt φ) (md φ) + u2 (lf φ) (md φ) * u2 (rt φ) (md φ) := fun φ => by
      simp only [D, u1, u2]
      generalize c (lf φ) k = α
      generalize c (rt φ) k = β
      generalize w k = γ
      rw [show α - β - γ = α - (β + γ) by ring, show β - α - γ = β - (α + γ) by ring, show Real.cos (α - β) = Real.cos (α + γ - (β + γ)) by ring_nf,
        Real.cos_sub α, Real.cos_sub β, Real.cos_sub (α + γ)]
      have : Real.cos (α + γ) * Real.cos (β + γ) + Real.sin (α + γ) * Real.sin (β + γ) = Real.cos α * Real.cos β + Real.sin α * Real.sin β := by
        rw [← Real.cos_sub, ← Real.cos_sub]; ring_nf
      linear_combination (u (lf φ) (md φ) * u (rt φ) (md φ)) * this
    have ck : Measurable fun a : A → ℝ => c a k := mc.comp (measurable_id.prodMk measurable_const)
    have b2 : ∀ x y s t : ℝ, |x| ≤ 1 → |y| ≤ 1 → |s| ≤ 1 → |t| ≤ 1 → |x * s - y * t| ≤ 2 := fun x y s t hx hy hs ht => by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_one₀ hx (abs_nonneg s) hs
      have := mul_le_one₀ hy (abs_nonneg t) ht
      linarith
    have J : ∀ z : (A → ℝ) → (F → ℝ) → ℝ, Measurable (fun q : (A → ℝ) × (F → ℝ) => z q.1 q.2) → (∀ a f, |z a f| ≤ 2) →
        Integrable (fun φ : ((A ⊕ A) ⊕ F → ℝ) => z (lf φ) (md φ) * z (rt φ) (md φ)) (free ((A ⊕ A) ⊕ F) ρ) := fun z mz hz =>
      Integrable.of_bound (C := 2 * 2) ((mz.comp (ml.prodMk mm)).mul (mz.comp (mr.prodMk mm))).aestronglyMeasurable (ae_of_all _ fun φ => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hz _ _) (hz _ _) (abs_nonneg _) (by norm_num))
    have m1 : Measurable fun q : (A → ℝ) × (F → ℝ) => c q.1 k := ck.comp measurable_fst
    change 0 ≤ ∫ φ, D (φ, k) ∂_
    simp only [e]
    rw [integral_add]
    · exact add_nonneg (fub u1) (fub u2)
    · exact J u1 ((mu.mul (Real.measurable_cos.comp m1)).sub (mv.mul (Real.measurable_cos.comp (m1.add_const _)))) fun a f =>
        b2 _ _ _ _ (bu _ _) (bv _ _) (cb _) (cb _)
    · exact J u2 ((mu.mul (Real.measurable_sin.comp m1)).sub (mv.mul (Real.measurable_sin.comp (m1.add_const _)))) fun a f =>
        b2 _ _ _ _ (bu _ _) (bv _ _) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  rw [← integral_integral_swap (f := fun φ k => D (φ, k)) ID] at pos
  have ci : ∀ h : (B → ℝ) → ℝ, Measurable h → ∀ x : ℝ, Integrable (fun k => x * Real.cos (h k)) (gm B) := fun h mh x =>
    (Integrable.of_bound (C := 1) (Real.measurable_cos.comp mh).aestronglyMeasurable (ae_of_all _ fun k => by rw [Real.norm_eq_abs]; exact cb _)).const_mul x
  have ca : ∀ a : A → ℝ, Measurable fun k : B → ℝ => c a k := fun a => mc.comp (measurable_const.prodMk measurable_id)
  have inner : ∀ φ : ((A ⊕ A) ⊕ F → ℝ), ∫ k, D (φ, k) ∂gm B = u (lf φ) (md φ) * u (rt φ) (md φ) * crI_K (fun b => lf φ (p b) - rt φ (p b)) +
      v (lf φ) (md φ) * v (rt φ) (md φ) * crI_K (fun b => lf φ (p b) - rt φ (p b)) -
      (u (lf φ) (md φ) * v (rt φ) (md φ) * crI_K (fun b => lf φ (p b) - rt φ (p b) - g b) +
        v (lf φ) (md φ) * u (rt φ) (md φ) * crI_K (fun b => rt φ (p b) - lf φ (p b) - g b)) := fun φ => by
    have i1 := ci _ ((ca (lf φ)).sub (ca (rt φ)))
    have i2 := ci _ (((ca (lf φ)).sub (ca (rt φ))).sub mw)
    have i3 := ci _ (((ca (rt φ)).sub (ca (lf φ))).sub mw)
    simp only [D]
    refine (crI_int4 (i1 _) (i1 _) (i2 _) (i3 _)).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    congr 2
    · congr 1; exact G1 _ _
    · congr 1; exact G1 _ _
    · congr 1; exact G2 _ _
    · congr 1; exact G2 _ _
  simp only [inner] at pos
  have md1 : Measurable fun φ : ((A ⊕ A) ⊕ F → ℝ) => crI_K fun b => lf φ (p b) - rt φ (p b) := crI_K_meas.comp (by unfold lf rt; fun_prop)
  have md2 : Measurable fun φ : ((A ⊕ A) ⊕ F → ℝ) => crI_K fun b => lf φ (p b) - rt φ (p b) - g b := crI_K_meas.comp (by unfold lf rt; fun_prop)
  have md3 : Measurable fun φ : ((A ⊕ A) ⊕ F → ℝ) => crI_K fun b => rt φ (p b) - lf φ (p b) - g b := crI_K_meas.comp (by unfold lf rt; fun_prop)
  have j1 := crI_I3 (free ((A ⊕ A) ⊕ F) ρ) _ _ _ ul ur md1 (fun _ => bu _ _) (fun _ => bu _ _) fun _ => crI_K_le _
  have j2 := crI_I3 (free ((A ⊕ A) ⊕ F) ρ) _ _ _ vl vr md1 (fun _ => bv _ _) (fun _ => bv _ _) fun _ => crI_K_le _
  have j3 := crI_I3 (free ((A ⊕ A) ⊕ F) ρ) _ _ _ ul vr md2 (fun _ => bu _ _) (fun _ => bv _ _) fun _ => crI_K_le _
  have j4 := crI_I3 (free ((A ⊕ A) ⊕ F) ρ) _ _ _ vl ur md3 (fun _ => bv _ _) (fun _ => bu _ _) fun _ => crI_K_le _
  rw [crI_int4 j1 j2 j3 j4] at pos
  have s := crI_swap (ρ := ρ) (fun a b (f : F → ℝ) => v a f * u b f * crI_K fun i => b (p i) - a (p i) - g i)
  have s' : ∫ φ, v (rt φ) (md φ) * u (lf φ) (md φ) * crI_K (fun i => lf φ (p i) - rt φ (p i) - g i) ∂free ((A ⊕ A) ⊕ F) ρ =
      ∫ φ, u (lf φ) (md φ) * v (rt φ) (md φ) * crI_K (fun i => lf φ (p i) - rt φ (p i) - g i) ∂free ((A ⊕ A) ⊕ F) ρ :=
    integral_congr_ae (ae_of_all _ fun φ => by ring)
  rw [s, s'] at pos
  linarith
end
end Rg
