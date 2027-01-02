import RealTime.LatWFock
import RealTime.LatWSharp

/-!
# The limit on the half-space

`HLim`: what is used about a sequence of states on the half-space.  `wframe`: the lattice vectors converge.  `wevo`: the evolutions converge for `Re z ≥ 0`.  `wsharp_exists`: the one-particle vectors of the field at time zero exist in the limit.
`wweyl`: the operators `exp(i φ(h))` at time zero converge to Weyl operators.  `wwords`: words converge.
-/

open Finset Filter Topology MeasureTheory
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Flat DSTriviality.OS
open RealTime.AdsT (HTest PosT HalfCov trefl slide tvec)

/-! ### Coefficients -/

/-- `y₃⁻³ f(y)` as a test function on `ℝ⁴`. -/
noncomputable def fl4 (f : HTest) : Test :=
  have h : Inside f.1 := ⟨f.1.continuous, f.1.hasCompactSupport, f.2⟩
  ⟨⟨ww f.1, ww_cont h⟩, ww_supp h⟩

lemma fl4_apply (f : HTest) (y : Fin 4 → ℝ) : fl4 f y = (y 3 ^ 3)⁻¹ * f.1 y := rfl

lemma fl4_half (f : HTest) {y : Fin 4 → ℝ} (h : fl4 f y ≠ 0) : 0 < y 3 := f.2 (subset_tsupport _ (right_ne_zero_of_mul h))

lemma smearA_sm (q a : ℝ) (f : HTest) : smearA q a f = sm q a (fl4 f) := rfl

/-- `y₂⁻³ h(y)` as a test function on space. -/
noncomputable def lo (h : SpaceTest) : Test3 := ⟨⟨fun y => (y 2 ^ 3)⁻¹ * h.1 y, by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases k : y ∈ tsupport h.1
  · have p : 0 < y 2 := h.2 k
    exact (((continuous_apply 2).continuousAt.pow 3).inv₀ (pow_ne_zero 3 p.ne')).mul h.1.continuous.continuousAt
  · have e : (fun y => (y 2 ^ 3)⁻¹ * h.1 y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport h.1).isOpen_compl.mem_nhds k] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    exact e.continuousAt⟩, HasCompactSupport.intro' h.1.hasCompactSupport.isCompact h.1.hasCompactSupport.isClosed fun y hy => by
    change (y 2 ^ 3)⁻¹ * h.1 y = 0
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]⟩

lemma lo_half (h : SpaceTest) : Half3 (lo h) := fun _ hy => h.2 (subset_tsupport _ (right_ne_zero_of_mul hy))

lemma sharpA_eq {q : ℝ} (q0 : 0 ≤ q) (a : ℝ) (h : SpaceTest) : sharpA q a h = sharp (q ^ 2) 1 a (lo h) := by
  unfold sharp; rw [div_one, Real.sqrt_sq q0]; rfl

lemma fl4_ten (ε : ℝ) (h : SpaceTest) : fl4 (tenA ε h) = ten ε (lo h) := by
  ext y
  change (y 3 ^ 3)⁻¹ * (bump ε (y 0) * h.1 (Fin.tail y)) = bump ε (y 0) * ((Fin.tail y 2 ^ 3)⁻¹ * h.1 (Fin.tail y))
  rw [show Fin.tail y 2 = y 3 from rfl]; ring

section coef
variable {q a : ℝ} (ap : 0 < a)
include ap

lemma smearA_apply (f : HTest) (x : Site) : smearA q a f x = q * a ^ 3 * fl4 f (Gap.ptr a x) := by rw [smearA_sm, sm_apply ap]

lemma smearA_add (f g : HTest) : smearA q a (f + g) = smearA q a f + smearA q a g := by
  ext x; rw [FunLike.coe_add, Pi.add_apply, smearA_apply ap, smearA_apply ap, smearA_apply ap, fl4_apply, fl4_apply, fl4_apply, AdsT.add_val]; ring

lemma smearA_sub (f g : HTest) : smearA q a (f - g) = smearA q a f - smearA q a g := by
  ext x; rw [FunLike.coe_sub, Pi.sub_apply, smearA_apply ap, smearA_apply ap, smearA_apply ap, fl4_apply, fl4_apply, fl4_apply, AdsT.sub_val]; ring

lemma smearA_refl (f : HTest) : smearA q a (trefl f) = mv th (smearA q a f) := by
  have e : fl4 (trefl f) = timeRefl (fl4 f) := by
    ext y
    change (y 3 ^ 3)⁻¹ * f.1 (cubeSym 1 _ y) = (cubeSym 1 _ y 3 ^ 3)⁻¹ * f.1 (cubeSym 1 _ y)
    congr 3
    simp [cubeSym]
  rw [smearA_sm, e, sm_refl ap]; rfl

lemma smearA_half (f : HTest) {x : Site} (h : smearA q a f x ≠ 0) : 0 < x 3 := by
  rw [smearA_apply ap] at h
  have := fl4_half f (right_ne_zero_of_mul h)
  change 0 < a * (x 3 : ℝ) at this
  exact_mod_cast pos_of_mul_pos_right this ap.le

lemma smearA_fut {f : HTest} (hf : PosT f) (x : Site) (h : smearA q a f x ≠ 0) : 0 ≤ x 0 := by
  rw [smearA_apply ap] at h
  have := hf _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  change 0 < a * (x 0 : ℝ) at this
  have : (0 : ℝ) < x 0 := pos_of_mul_pos_right this ap.le
  exact_mod_cast this.le

/-- The smeared field as an element of `Fut`. -/
noncomputable def wA (q : ℝ) (f : PA) : Fut := ⟨smearA q a f.1, smearA_fut ap f.2⟩

end coef

/-- **What is used about the states on the half-space.** -/
structure HLim (S : Site → ℝ) (J : ℝ) (ζ : ℝ → ℝ) (a q : ℕ → ℝ) (σ : ℕ → ProbabilityMeasure (Site → ℝ)) (C : HTest → HTest → ℝ) : Prop extends HSeq S J ζ a q σ where
  small : ∀ R : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ δ : ℝ, 0 ≤ δ → ∀ u : Site →₀ ℝ, (∀ x, |u x| ≤ δ * (q n * a n ^ 3)) → (∀ x, R < ‖Gap.ptr (a n) x‖ → u x = 0) → (∀ x, u x ≠ 0 → 0 < x 3) → ‖fld (l2 n) u‖ ≤ B * δ
  hC : HalfCov C
  law : ∀ f : HTest, Tendsto (fun n => chr (σ n) (smearA (q n) (a n) f)) atTop (𝓝 (Real.exp (-(C f f) / 2)))
  dist : ∀ f : HTest, Tendsto (fun n => ‖fld (l2 n) (smearA (q n) (a n) f)‖ ^ 2) atTop (𝓝 (C f f))

section seq
variable {S : Site → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a q : ℕ → ℝ} {σ : ℕ → ProbabilityMeasure (Site → ℝ)} {C : HTest → HTest → ℝ} (L : HLim S J ζ a q σ C)
  {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] {v : ∀ n, Fut → H n} {T : ∀ n, H n →L[ℂ] H n} {W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n}
  {E : ∀ n, ℂ → H n →L[ℂ] H n} (Q : ∀ n, Theory (σ n) (v n) (T n) (W n) (E n))
  {G K : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {w : HTest → G} {EE : ℂ → G →L[ℂ] G} {P : (Fin 3 → ℝ) → G →L[ℂ] G} {k : HTest → K} {E₁ : ℂ → K →L[ℂ] K} {P₁ : (Fin 3 → ℝ) → K →L[ℂ] K} (X : AdsT.Theory C w EE P k E₁ P₁)

/-- The vectors of the smeared fields. -/
noncomputable def VA (ap : ∀ n, 0 < a n) (q : ℕ → ℝ) (v : ∀ n, Fut → H n) (n : ℕ) (f : PA) : H n := v n (wA (ap n) (q n) f)

include L Q X in
omit [∀ n, CompleteSpace (H n)] [CompleteSpace G] in
theorem wframe : Frame (VA L.c.ap q v) fun f : PA => w f.1 := by
  refine ⟨fun f g => ?_, dense_lc ?_⟩
  · rw [X.inner_field _ _ f.2 g.2]
    refine (L.law (g.1 - trefl f.1)).congr fun n => ?_
    rw [VA, VA, (Q n).ip, smearA_sub (L.c.ap n), smearA_refl (L.c.ap n)]; rfl
  · have := X.dyn.dense
    have e : w '' {f | PosT f} = Set.range fun f : PA => w f.1 := by
      ext x; constructor
      · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩
      · rintro ⟨f, rfl⟩; exact ⟨f.1, f.2, rfl⟩
    rwa [e] at this

/-- The shift in time. -/
def shA (t : ℝ) (t0 : 0 ≤ t) (f : PA) : PA := ⟨slide (tvec t) f.1, AdsT.pos_slide (by simpa using t0) f.2⟩

include L Q in
omit [∀ n, CompleteSpace (H n)] in
theorem wshift {t : ℝ} (t0 : 0 ≤ t) {m : ℕ → ℕ} (ka : Tendsto (fun n => a n * m n) atTop (𝓝 t)) (f : PA) :
    Tendsto (fun n => ‖(T n ^ m n) (VA L.c.ap q v n f) - VA L.c.ap q v n (shA t t0 f)‖) atTop (𝓝 0) := by
  obtain ⟨R, R0, h0, -⟩ := Gap.test_sup (fl4 f.1)
  obtain ⟨B, B0, sml⟩ := L.small (R + t + 1)
  have uc : UniformContinuous (fl4 f.1) := (fl4 f.1).hasCompactSupport.uniformContinuous_of_continuous (fl4 f.1).continuous
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuous_iff.1 uc (ε / (2 * B)) (by positivity)
  filter_upwards [sml, (Metric.tendsto_nhds.1 ka) (min η 1) (by positivity)] with n h1 h2
  have ap := L.c.ap n
  have q0 := L.q0 n
  rw [Real.dist_eq, lt_min_iff] at h2
  rw [dist_zero_right, norm_norm, VA, (Q n).iter, VA]
  refine ((Q n).near (L.l2 n) (L.sym n) _ _).trans_lt ?_
  have tn : ∀ s : ℝ, 0 ≤ s → ‖timeVec s‖ = s := fun s hs => by rw [timeVec, Pi.norm_single, Real.norm_of_nonneg hs]
  have sh : fl4 (shA t t0 f).1 = shift (timeVec t) (fl4 f.1) := by
    ext y
    change (y 3 ^ 3)⁻¹ * f.1.1 (y - AdsT.hvec (tvec t)) = ((y - timeVec t) 3 ^ 3)⁻¹ * f.1.1 (y - timeVec t)
    have e : AdsT.hvec (tvec t) = timeVec t := by ext i; fin_cases i <;> simp [AdsT.hvec, tvec, timeVec]
    rw [e]; simp [timeVec]
  have pt : ∀ x : Site, Gap.ptr (a n) (x - Pi.single 0 (m n : ℤ)) = Gap.ptr (a n) x - timeVec (a n * m n) := fun x => by
    ext i; by_cases h : i = 0
    · subst h; simp [Gap.ptr, timeVec]; ring
    · simp [Gap.ptr, timeVec, h]
  have c1 : ∀ x, (tau^[m n] (wA ap (q n) f)).1 x = q n * a n ^ 3 * fl4 f.1 (Gap.ptr (a n) x - timeVec (a n * m n)) := fun x => by
    rw [tau_iter]; change smearA _ _ _ _ = _; rw [smearA_apply ap, pt]
  have c2 : ∀ x, (wA ap (q n) (shA t t0 f)).1 x = q n * a n ^ 3 * fl4 f.1 (Gap.ptr (a n) x - timeVec t) := fun x => by
    change smearA _ _ _ _ = _; rw [smearA_apply ap, sh]; rfl
  have mn : 0 ≤ a n * m n := by positivity
  have nm : ∀ s : ℝ, 0 ≤ s → s ≤ t + 1 → ∀ x : Site, R + t + 1 < ‖Gap.ptr (a n) x‖ → fl4 f.1 (Gap.ptr (a n) x - timeVec s) = 0 := fun s s0 s1 x hx => h0 _ (by
    have := norm_sub_norm_le (Gap.ptr (a n) x) (timeVec s); rw [tn s s0] at this; linarith)
  have b1 := h1 (ε / (2 * B)) (by positivity) ((tau^[m n] (wA ap (q n) f)).1 - (wA ap (q n) (shA t t0 f)).1) (fun x => ?_) (fun x hx => ?_) fun x hx => ?_
  · refine b1.trans_lt ?_
    rw [show B * (ε / (2 * B)) = ε / 2 by field_simp]; linarith
  · rw [FunLike.coe_sub, Pi.sub_apply, c1, c2, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (hη ?_).le
    rw [dist_eq_norm, sub_sub_sub_cancel_left, show timeVec t - timeVec (a n * m n) = timeVec (t - a n * m n) from (Pi.single_sub (f := fun _ : Fin 4 => ℝ) 0 _ _).symm, timeVec, Pi.norm_single, Real.norm_eq_abs, abs_sub_comm]
    exact h2.1
  · rw [FunLike.coe_sub, Pi.sub_apply, c1, c2, nm _ mn (by linarith [(abs_lt.1 h2.2).2]) x hx, nm t t0 (by linarith) x hx]; simp
  · rw [FunLike.coe_sub, Pi.sub_apply, c1, c2, ← mul_sub] at hx
    have e : ∀ s : ℝ, fl4 f.1 (Gap.ptr (a n) x - timeVec s) ≠ 0 → 0 < x 3 := fun s hs => by
      have := fl4_half f.1 hs
      have e3 : (Gap.ptr (a n) x - timeVec s) 3 = a n * x 3 := by simp [Gap.ptr, timeVec]
      rw [e3] at this
      exact_mod_cast pos_of_mul_pos_right this ap.le
    by_cases z : fl4 f.1 (Gap.ptr (a n) x - timeVec (a n * m n)) = 0
    · exact e t fun z' => right_ne_zero_of_mul hx (by rw [z, z', sub_zero])
    · exact e _ z

include L Q X in
/-- **Convergence of the evolution.** -/
theorem wevo {z : ℂ} (hz : 0 ≤ z.re) : OConv (VA L.c.ap q v) (fun f : PA => w f.1) (fun n => E n (z / a n)) (EE z) := by
  have ap := L.c.ap
  have ka : Tendsto (fun n => a n * (⌈1 / a n⌉₊ : ℕ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 1) (h := fun n => 1 + a n) tendsto_const_nhds (by simpa using L.c.a0.const_add 1) (fun n => ?_) fun n => ?_
    · have := Nat.le_ceil (1 / a n); rw [div_le_iff₀ (ap n)] at this; dsimp only; linarith
    · have := ap n
      have h := (Nat.ceil_lt_add_one (show 0 ≤ 1 / a n by positivity)).le
      calc a n * (⌈1 / a n⌉₊ : ℕ) ≤ a n * (1 / a n + 1) := by gcongr
        _ = _ := by field_simp
  have B : Bare EE := ⟨X.dyn.zero, X.dyn.add, X.dyn.contr, X.dyn.adj, X.dyn.holo, X.dyn.cont⟩
  refine conv_evo (wframe L Q X) (fun n => (Q n).evo.toEvo) (evo_of B) (evol_dense B) ap (k := fun n => ⌈1 / a n⌉₊) (Eventually.of_forall fun n => ?_) ka ?_ hz
  · exact Nat.one_le_ceil_iff.2 (by have := ap n; positivity)
  · refine OConv.of_v (Eventually.of_forall fun n x => T_le Q n _ x) (X.dyn.contr 1 (by simp)) fun f => ?_
    have s := X.dyn.euclid 1 zero_le_one f.1 f.2
    rw [Complex.ofReal_one] at s
    rw [s]
    refine Conv.of_near fun ε ε0 => ⟨_, _, conv_v (shA 1 zero_le_one f), by simpa [shA] using ε0, ?_⟩
    exact (wshift L Q zero_le_one ka f).eventually_lt_const ε0

/-! ### The field at time zero -/

include L in
/-- The field at time zero is close to smeared fields. -/
theorem wnear (h : SpaceTest) {δ : ℝ} (δ0 : 0 < δ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ᶠ n in atTop, ‖fld (L.l2 n) (atZero (sharpA (q n) (a n) h) - smearA (q n) (a n) (tenA ε h))‖ ≤ δ := by
  obtain ⟨ε₀, e0, H⟩ := L.toHSeq.sharp_near (lo_half h) δ0
  refine ⟨ε₀, e0, fun ε h1 h2 => (H ε h1 h2).mono fun n hn => ?_⟩
  rw [sharpA_eq (L.q0 n).le, smearA_sm, fl4_ten]; exact hn

include L X in
omit [CompleteSpace G] in
/-- **The one-particle vector of the field at time zero exists.** -/
theorem wsharp_exists [CompleteSpace K] (h : SpaceTest) : ∃ ψ, IsAdsSharp k h ψ := by
  have hC := L.hC
  have cau : ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ε', 0 < ε → ε ≤ ε₀ → 0 < ε' → ε' ≤ ε₀ → ‖k (tenA ε h) - k (tenA ε' h)‖ ≤ δ := fun δ δ0 => by
    obtain ⟨ε₀, e0, N⟩ := wnear L h (half_pos δ0)
    refine ⟨ε₀, e0, fun ε ε' h1 h2 h3 h4 => ?_⟩
    have p1 := tenA_pos ε h
    have p2 := tenA_pos ε' h
    have pm : PosT (((-1 : ℝ)) • tenA ε' h) := AdsT.posT_smul _ p2
    have e : k (tenA ε h) - k (tenA ε' h) = k (tenA ε h - tenA ε' h) := by
      rw [sub_eq_add_neg (tenA ε h), ← neg_one_smul ℝ (tenA ε' h), k_add X hC p1 pm, k_smul X hC _ p2]; push_cast; rw [neg_one_smul, sub_eq_add_neg]
    have ps : PosT (tenA ε h - tenA ε' h) := by rw [sub_eq_add_neg (tenA ε h), ← neg_one_smul ℝ (tenA ε' h)]; exact AdsT.posT_add p1 pm
    have b : C (tenA ε h - tenA ε' h) (tenA ε h - tenA ε' h) ≤ δ ^ 2 := by
      refine le_of_tendsto (L.dist _) ?_
      filter_upwards [N ε h1 h2, N ε' h3 h4] with n a1 a2
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [smearA_sub (L.c.ap n), ← sub_sub_sub_cancel_left _ _ (atZero (sharpA (q n) (a n) h)), map_sub]
      exact (norm_sub_le _ _).trans (by linarith)
    refine le_of_sq_le_sq ?_ δ0.le
    rw [e]
    have i := X.inner_one _ _ ps ps
    rw [inner_self_eq_norm_sq_to_K] at i
    have i : ‖k (tenA ε h - tenA ε' h)‖ ^ 2 = C (trefl (tenA ε h - tenA ε' h)) (tenA ε h - tenA ε' h) := Complex.ofReal_injective (by push_cast; exact i)
    rw [i]
    have := AdsT.refl_le hC ⟨_, ps⟩ ⟨_, ps⟩
    dsimp only at this; linarith
  have : Cauchy (map (fun ε => k (tenA ε h)) (𝓝[>] (0 : ℝ))) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun δ δ0 => ?_⟩
    obtain ⟨ε₀, e0, N⟩ := cau (δ / 2) (half_pos δ0)
    refine ⟨_, image_mem_map (Ioc_mem_nhdsGT e0), ?_⟩
    rintro _ ⟨ε, h1, rfl⟩ _ ⟨ε', h2, rfl⟩
    rw [dist_eq_norm]; exact (N ε ε' h1.1 h1.2 h2.1 h2.2).trans_lt (by linarith)
  exact cauchy_map_iff_exists_tendsto.1 this

/-- The sum of a field near time zero and another one. -/
noncomputable def addA (ε : ℝ) (h : SpaceTest) (g : PA) : PA := ⟨tenA ε h + g.1, AdsT.posT_add (tenA_pos ε h) g.2⟩

include L Q X in
omit [∀ n, CompleteSpace (H n)] [CompleteSpace G] in
/-- **The field at time zero converges.** -/
theorem wweyl {e : K → G} (F : Coherent C w EE k E₁ e) {h : SpaceTest} {ψ : K} (hψ : IsAdsSharp k h ψ) {A : G →L[ℂ] G} (hA : IsWeylOp e ψ A) :
    OConv (VA L.c.ap q v) (fun f : PA => w f.1) (fun n => W n (sharpA (q n) (a n) h)) A := by
  have Fr := wframe L Q X
  have hC := L.hC
  refine OConv.of_v (Eventually.of_forall fun n x => ((Q n).W_iso _ x).le) (fun x => (weylOp_iso F hA x).le) fun g => ?_
  have lat : ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ᶠ n in atTop, ‖W n (sharpA (q n) (a n) h) (VA L.c.ap q v n g) - VA L.c.ap q v n (addA ε h g)‖ ≤ δ := fun δ δ0 => by
    obtain ⟨ε₀, e0, nr⟩ := wnear L h δ0
    refine ⟨ε₀, e0, fun ε εp εl => (nr ε εp εl).mono fun n hn => ?_⟩
    rw [VA, VA, (Q n).W_v _ _ (plus _ _) rfl]
    refine ((Q n).near (L.l2 n) (L.sym n) _ _).trans ?_
    have : (plus (sharpA (q n) (a n) h) (wA (L.c.ap n) (q n) g)).1 - (wA (L.c.ap n) (q n) (addA ε h g)).1 = atZero (sharpA (q n) (a n) h) - smearA (q n) (a n) (tenA ε h) := by
      change atZero _ + smearA _ _ g.1 - smearA _ _ (tenA ε h + g.1) = _
      rw [smearA_add (L.c.ap n)]; abel
    rw [this]; exact hn
  have nl : Tendsto (fun ε => ‖w (addA ε h g).1‖) (𝓝[>] 0) (𝓝 ‖w g.1‖) := by
    refine Metric.tendsto_nhds.2 fun δ δ0 => ?_
    obtain ⟨ε₀, e0, nr⟩ := lat (δ / 2) (by linarith)
    filter_upwards [Ioc_mem_nhdsGT e0] with ε hε
    have t1 := ((conv_v (V := VA L.c.ap q v) (W := fun f : PA => w f.1) (addA ε h g)).norm Fr).sub ((conv_v (V := VA L.c.ap q v) (W := fun f : PA => w f.1) g).norm Fr)
    have : |‖w (addA ε h g).1‖ - ‖w g.1‖| ≤ δ / 2 := by
      refine le_of_tendsto t1.abs ((nr ε hε.1 hε.2).mono fun n hn => ?_)
      rw [← (Q n).W_iso (sharpA (q n) (a n) h) (VA L.c.ap q v n g), abs_sub_comm]
      exact (abs_norm_sub_norm_le _ _).trans hn
    rw [Real.dist_eq]; linarith
  have ec : Continuous e := F.fock.cont
  set χ : ℝ → K := fun ε => Complex.I • k (tenA ε h + g.1) with hχ
  have χl : Tendsto χ (𝓝[>] 0) (𝓝 (Complex.I • k g.1 + Complex.I • ψ)) := by
    have := (Tendsto.add_const (k g.1) hψ).const_smul Complex.I
    rw [smul_add, add_comm] at this
    refine this.congr fun ε => ?_
    rw [hχ]; dsimp only; rw [k_add X hC (tenA_pos ε h) g.2]
  have en : ∀ φ, 0 < ‖e φ‖ := fun φ => norm_pos_iff.2 fun h => by
    have := F.ip φ φ; rw [h, inner_zero_left] at this; exact Complex.exp_ne_zero _ this.symm
  have rl : Tendsto (fun ε => w (addA ε h g).1) (𝓝[>] 0) (𝓝 (A (w g.1))) := by
    have r1 : ∀ ε, w (addA ε h g).1 = ((‖w (addA ε h g).1‖ / ‖e (χ ε)‖ : ℝ) : ℂ) • e (χ ε) := fun ε => by
      have : w (addA ε h g).1 = ((Real.exp (-(C (addA ε h g).1 (addA ε h g).1) / 2) : ℝ) : ℂ) • e (χ ε) := F.vec _ (addA ε h g).2
      rw [this, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_div_cancel_right₀ _ (en _).ne']
    have t := ((Complex.continuous_ofReal.tendsto _).comp (nl.div ((ec.norm.tendsto _).comp χl) (en _).ne')).smul ((ec.tendsto _).comp χl)
    have re : (inner ℂ ψ (k g.1)).im = 0 := by
      have l := (Complex.continuous_im.tendsto _).comp (Tendsto.inner hψ (tendsto_const_nhds (x := k g.1)))
      refine tendsto_nhds_unique l (tendsto_const_nhds.congr fun ε => ?_)
      change 0 = (inner ℂ (k (tenA ε h)) (k g.1)).im
      rw [X.inner_one _ _ (tenA_pos ε h) g.2, Complex.ofReal_im]
    have a1 : A (w g.1) = ((Real.exp (-(C g.1 g.1) / 2) * Real.exp (-‖ψ‖ ^ 2 / 2 - (inner ℂ ψ (k g.1)).re) : ℝ) : ℂ) • e (Complex.I • k g.1 + Complex.I • ψ) := by
      rw [F.vec _ g.2, map_smul, hA, smul_smul]
      congr 1
      have : inner ℂ (Complex.I • ψ) (Complex.I • k g.1) = ((inner ℂ ψ (k g.1)).re : ℂ) := by
        rw [ip_I]; exact Complex.ext (by simp) (by simpa using re)
      rw [this]; push_cast; rfl
    have a2 : A (w g.1) = ((‖w g.1‖ / ‖e (Complex.I • k g.1 + Complex.I • ψ)‖ : ℝ) : ℂ) • e (Complex.I • k g.1 + Complex.I • ψ) := by
      have n := weylOp_iso F hA (w g.1)
      rw [← n, a1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_div_cancel_right₀ _ (en _).ne']
    rw [a2]
    exact t.congr fun ε => (r1 ε).symm
  refine Conv.of_near fun δ δ0 => ?_
  obtain ⟨ε₀, e0, nr⟩ := lat (δ / 2) (by linarith)
  obtain ⟨ε, h1, h2⟩ := (((Metric.tendsto_nhds.1 rl) δ δ0).and (Ioc_mem_nhdsGT e0)).exists
  refine ⟨_, _, conv_v (addA ε h g), by rw [← dist_eq_norm, dist_comm]; exact h1, (nr ε h2.1 h2.2).mono fun n hn => by linarith⟩

include L Q X in
/-- **Words converge.** -/
theorem wwords {e : K → G} (F : Coherent C w EE k E₁ e) {ψ : SpaceTest → K} (hψ : ∀ h, IsAdsSharp k h (ψ h)) {A : SpaceTest → G →L[ℂ] G} (hA : ∀ h, IsWeylOp e (ψ h) (A h)) (l : List (ℂ × SpaceTest)) (hl : ∀ p ∈ l, 0 ≤ p.1.re) :
    OConv (VA L.c.ap q v) (fun f : PA => w f.1) (fun n => word (fun h => W n (sharpA (q n) (a n) h)) (fun z => E n (z / a n)) l) (word A EE l) :=
  OConv.prod (V := VA L.c.ap q v) (W := fun f : PA => w f.1) l (A := fun p n => W n (sharpA (q n) (a n) p.2) * E n (p.1 / a n)) (B := fun p => A p.2 * EE p.1)
    fun p hp => (wweyl L Q X F (hψ p.2) (hA p.2)).mul (wevo L Q X (hl p hp))

end seq

end RealTime.Lat
