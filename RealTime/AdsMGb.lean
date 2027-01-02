import RealTime.AdsMGa
import RealTime.SoftVi
/-!
# The smeared two-point function

`A2 σ a f h = ⟨φ(f) φ(h)⟩` for the smeared field `aver a f = a³ ∑ f(ax) φ_x`; it is a finite sum (`two_sum`), bilinear, and the inequalities of `RealTime/AdsMGa.lean` hold for it.
-/
open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal
open FlatTriviality
namespace RealTime.AdsM
open DSTriviality DSTriviality.Dom DSTriviality.Flat
open DSTriviality.Current (Z4 zb mem_zb)
open DSTriviality.Phi4 (Cfg Loc)
open RealTime.Soft (aver refl3)

/-- The smeared two-point function. -/
noncomputable def A2 (σ : ProbabilityMeasure Cfg) (a : ℝ) (f h : (Fin 4 → ℝ) → ℝ) : ℝ := ∫ φ, aver a f φ * aver a h φ ∂(σ : Measure Cfg)

variable {D D' : Z4 → Prop} {γ γ' : Z4 → ℝ} {l b U a : ℝ} {σ μ : ProbabilityMeasure Cfg} {f f' h h' : (Fin 4 → ℝ) → ℝ}

lemma aver_sum {s : Finset Z4} (o : ∀ x ∉ s, f (fun i => a * x i) = 0) : aver a f = lin s fun x => a ^ 3 * f fun i => a * x i := by
  ext φ
  unfold aver lin
  rw [tsum_eq_sum (s := s) fun x hx => by rw [o x hx, zero_mul], Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma St.loc (hl : 0 < l) (hσ : St hl b γ D σ) (g0 : ∀ x, D x → 0 ≤ γ x) {s : Finset Z4} {F : Cfg → ℝ} (hF : Loc s F) : Integrable F (σ : Measure Cfg) := by
  obtain ⟨M, hM⟩ := (good_phi hl b).bdd 1
  exact lim_int (good_phi hl b).nice (dK_below g0) hM hσ hF

lemma S2_int (hl : 0 < l) (hσ : St hl b γ D σ) (g0 : ∀ x, D x → 0 ≤ γ x) (x y : Z4) : Integrable (fun φ : Cfg => φ x * φ y) (σ : Measure Cfg) := by
  classical
  have := hσ.loc hl g0 ((lin_loc {x, y} fun z => if z = x then 1 else 0).mul (lin_loc {x, y} fun z => if z = y then 1 else 0))
  refine this.congr (ae_of_all _ fun φ => ?_)
  show lin {x, y} _ φ * lin {x, y} _ φ = _
  rw [Gap.lin_two x φ (by simp), Gap.lin_two y φ (by simp)]

lemma two_sum (hl : 0 < l) (hσ : St hl b γ D σ) (g0 : ∀ x, D x → 0 ≤ γ x) {s : Finset Z4} (o : ∀ x ∉ s, f (fun i => a * x i) = 0) (o' : ∀ x ∉ s, h (fun i => a * x i) = 0) :
    Integrable (fun φ => aver a f φ * aver a h φ) (σ : Measure Cfg) ∧ A2 σ a f h = ∑ x ∈ s, ∑ y ∈ s, a ^ 3 * f (fun i => a * x i) * (a ^ 3 * h fun i => a * y i) * S2 σ x y := by
  unfold A2
  rw [aver_sum o, aver_sum o']
  refine ⟨hσ.loc hl g0 ((lin_loc s _).mul (lin_loc s _)), ?_⟩
  unfold lin
  simp only [Finset.sum_mul_sum]
  have i : ∀ x y : Z4, Integrable (fun φ : Cfg => a ^ 3 * f (fun i => a * x i) * φ x * (a ^ 3 * h (fun i => a * y i) * φ y)) (σ : Measure Cfg) := fun x y =>
    ((S2_int hl hσ g0 x y).const_mul (a ^ 3 * f (fun i => a * x i) * (a ^ 3 * h fun i => a * y i))).congr (ae_of_all _ fun φ => by dsimp only; ring)
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => i x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => i x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold S2
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun φ => by dsimp only; ring)

/-- The sites of a compact support. -/
lemma sites (a0 : 0 < a) {f h : (Fin 4 → ℝ) → ℝ} (kf : HasCompactSupport f) (kh : HasCompactSupport h) : ∃ s : Finset Z4, (∀ x ∉ s, f (fun i => a * x i) = 0) ∧ ∀ x ∉ s, h (fun i => a * x i) = 0 := by
  classical
  obtain ⟨s, h1⟩ := Soft.V.scale_fin a0 kf
  obtain ⟨t, h2⟩ := Soft.V.scale_fin a0 kh
  exact ⟨s ∪ t, fun x hx => h1 x fun k => hx (mem_union_left _ k), fun x hx => h2 x fun k => hx (mem_union_right _ k)⟩

/-- The sites of a compact support in the half-space. -/
lemma ins_zero (a0 : 0 < a) (hf : ∀ y : Fin 4 → ℝ, y 3 ≤ 0 → f y = 0) {x : Z4} (hx : ¬ HS x) : f (fun i => a * x i) = 0 :=
  hf _ (mul_nonpos_of_nonneg_of_nonpos a0.le (by unfold HS at hx; exact_mod_cast not_lt.1 hx))

lemma ins_out {f : (Fin 4 → ℝ) → ℝ} (hf : Inside f) (y : Fin 4 → ℝ) (hy : y 3 ≤ 0) : f y = 0 := by
  by_contra k
  have : 0 < y 3 := hf.2.2 (subset_tsupport _ k)
  linarith

/-- **Comparison of the smeared functions.** -/
lemma A2_le (hl : 0 < l) (a0 : 0 < a) (hσ : St hl b γ D σ) (hμ : St hl b γ' D' μ) (g0 : ∀ x, D x → 0 ≤ γ x) (g0' : ∀ x, D' x → 0 ≤ γ' x) (kf : HasCompactSupport f) (kh : HasCompactSupport h) (f0 : ∀ y, 0 ≤ f y) (h0 : ∀ y, 0 ≤ h y)
    (out : ∀ x : Z4, ¬ D x → f (fun i => a * x i) = 0 ∧ h (fun i => a * x i) = 0) (le : ∀ x y, D x → D y → S2 σ x y ≤ S2 μ x y) : A2 σ a f h ≤ A2 μ a f h := by
  obtain ⟨s, h1, h2⟩ := sites a0 kf kh
  rw [(two_sum hl hσ g0 h1 h2).2, (two_sum hl hμ g0' h1 h2).2]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hx : D x
  · by_cases hy : D y
    · exact mul_le_mul_of_nonneg_left (le x y hx hy) (mul_nonneg (mul_nonneg (by positivity) (f0 _)) (mul_nonneg (by positivity) (h0 _)))
    · rw [(out y hy).2]; simp
  · rw [(out x hx).1]; simp

lemma A2_nn (hl : 0 < l) (a0 : 0 < a) (hσ : St hl b γ D σ) (g0 : ∀ x, D x → 0 ≤ γ x) (gU : ∀ x, D x → γ x ≤ U) (kf : HasCompactSupport f) (kh : HasCompactSupport h) (f0 : ∀ y, 0 ≤ f y) (h0 : ∀ y, 0 ≤ h y)
    (out : ∀ x : Z4, ¬ D x → f (fun i => a * x i) = 0 ∧ h (fun i => a * x i) = 0) : 0 ≤ A2 σ a f h := by
  obtain ⟨s, h1, h2⟩ := sites a0 kf kh
  rw [(two_sum hl hσ g0 h1 h2).2]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  by_cases hx : D x
  · by_cases hy : D y
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (f0 _)) (mul_nonneg (by positivity) (h0 _))) (S2_nn hl hσ g0 gU hx hy)
    · rw [(out y hy).2]; simp
  · rw [(out x hx).1]; simp

lemma A2_symm (σ : ProbabilityMeasure Cfg) (a : ℝ) (f h : (Fin 4 → ℝ) → ℝ) : A2 σ a f h = A2 σ a h f := by unfold A2; simp only [mul_comm]

/-- Bilinearity. -/
lemma A2_lin (hl : 0 < l) (a0 : 0 < a) (hσ : St hl b γ D σ) (g0 : ∀ x, D x → 0 ≤ γ x) (kf : HasCompactSupport f) (kf' : HasCompactSupport f') (kh : HasCompactSupport h) (p q : ℝ) :
    A2 σ a (fun y => p * f y + q * f' y) h = p * A2 σ a f h + q * A2 σ a f' h := by
  classical
  obtain ⟨s, h1, h2⟩ := sites a0 kf kf'
  obtain ⟨t, h3, -⟩ := sites a0 kh kh
  have o1 : ∀ x ∉ s ∪ t, f (fun i => a * x i) = 0 := fun x hx => h1 x fun k => hx (mem_union_left _ k)
  have o2 : ∀ x ∉ s ∪ t, f' (fun i => a * x i) = 0 := fun x hx => h2 x fun k => hx (mem_union_left _ k)
  have o3 : ∀ x ∉ s ∪ t, h (fun i => a * x i) = 0 := fun x hx => h3 x fun k => hx (mem_union_right _ k)
  rw [(two_sum hl hσ g0 o1 o3).2, (two_sum hl hσ g0 o2 o3).2, (two_sum hl hσ g0 (f := fun y => p * f y + q * f' y) (fun x hx => by rw [o1 x hx, o2 x hx]; ring) o3).2]
  simp only [mul_sum, ← sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma A2_sub (hl : 0 < l) (a0 : 0 < a) (hσ : St hl b γ D σ) (g0 : ∀ x, D x → 0 ≤ γ x) (kf : HasCompactSupport f) (kf' : HasCompactSupport f') (kh : HasCompactSupport h) :
    A2 σ a (fun y => f y - f' y) h = A2 σ a f h - A2 σ a f' h := by
  have := A2_lin hl a0 hσ g0 kf kf' kh 1 (-1)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at this
  exact this

/-- `|⟨φ(f)φ(h)⟩| ≤ ⟨φ(F)φ(H)⟩` for `|f| ≤ F`, `|h| ≤ H`. -/
lemma A2_abs (hl : 0 < l) (a0 : 0 < a) (hσ : St hl b γ D σ) (g0 : ∀ x, D x → 0 ≤ γ x) (gU : ∀ x, D x → γ x ≤ U) {F H : (Fin 4 → ℝ) → ℝ} (kF : HasCompactSupport F) (kH : HasCompactSupport H) (fF : ∀ y, |f y| ≤ F y) (hH : ∀ y, |h y| ≤ H y)
    (out : ∀ x : Z4, ¬ D x → f (fun i => a * x i) = 0 ∧ h (fun i => a * x i) = 0 ∧ F (fun i => a * x i) = 0 ∧ H (fun i => a * x i) = 0) : |A2 σ a f h| ≤ A2 σ a F H := by
  obtain ⟨s, h1, h2⟩ := sites a0 kF kH
  have o1 : ∀ x ∉ s, f (fun i => a * x i) = 0 := fun x hx => abs_nonpos_iff.1 ((fF _).trans (h1 x hx).le)
  have o2 : ∀ x ∉ s, h (fun i => a * x i) = 0 := fun x hx => abs_nonpos_iff.1 ((hH _).trans (h2 x hx).le)
  rw [(two_sum hl hσ g0 h1 h2).2, (two_sum hl hσ g0 o1 o2).2]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  by_cases hx : D x
  · by_cases hy : D y
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (S2_nn hl hσ g0 gU hx hy), abs_of_pos (by positivity : 0 < a ^ 3)]
      refine mul_le_mul_of_nonneg_right ?_ (S2_nn hl hσ g0 gU hx hy)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (fF _) (by positivity)) (mul_le_mul_of_nonneg_left (hH _) (by positivity)) (by positivity) (mul_nonneg (by positivity) ((abs_nonneg _).trans (fF _)))
    · rw [(out y hy).2.1, (out y hy).2.2.2]; simp
  · rw [(out x hx).1, (out x hx).2.2.1]; simp

lemma flp_pt (x : Z4) : refl3 (fun i => a * (x i : ℝ)) = fun i => a * (flp x i : ℝ) := by
  unfold refl3
  ext i; by_cases h : i = 3
  · subst h; rw [Function.update_self, flp3]; push_cast; ring
  · rw [Function.update_of_ne h, flpi x h]

lemma refl3_refl3 (y : Fin 4 → ℝ) : refl3 (refl3 y) = y := by unfold refl3; simp

lemma refl_cpt (kh : HasCompactSupport h) : HasCompactSupport fun y => h (refl3 y) := by
  have : Continuous (refl3 : (Fin 4 → ℝ) → Fin 4 → ℝ) := by unfold refl3; fun_prop
  exact kh.comp_homeomorph ⟨⟨refl3, refl3, refl3_refl3, refl3_refl3⟩, this, this⟩

/-- **Messager and Miracle-Solé, smeared**: for `f, h ≥ 0` in the half-space `⟨φ(f) φ(θh)⟩ ≤ ⟨φ(f) φ(h)⟩`, and both sides as sums over the half-space. -/
lemma A2_refl (hl : 0 < l) (a0 : 0 < a) (hμ : St hl b γ (fun _ => True) μ) (g0 : ∀ x, 0 ≤ γ x) (kf : HasCompactSupport f) (kh : HasCompactSupport h) (oh : ∀ y : Fin 4 → ℝ, y 3 ≤ 0 → h y = 0) :
    ∃ s : Finset Z4, (∀ x ∉ s, f (fun i => a * x i) = 0) ∧ (∀ x ∉ s, h (fun i => a * x i) = 0) ∧ A2 μ a f h - A2 μ a f (fun y => h (refl3 y)) = ∑ x ∈ s, ∑ y ∈ s, a ^ 3 * f (fun i => a * x i) * (a ^ 3 * h fun i => a * y i) * (S2 μ x y - S2 μ x (flp y)) := by
  classical
  obtain ⟨t, h1, h2⟩ := sites a0 kf kh
  set s := t ∪ t.image flp with hs
  have i1 : ∀ x ∉ s, f (fun i => a * x i) = 0 := fun x hx => h1 x fun k => hx (mem_union_left _ k)
  have i2 : ∀ x ∉ s, h (fun i => a * x i) = 0 := fun x hx => h2 x fun k => hx (mem_union_left _ k)
  have i3 : ∀ x ∉ s, h (refl3 fun i => a * x i) = 0 := fun x hx => by
    rw [flp_pt]; exact h2 _ fun k => hx (mem_union_right _ (mem_image.2 ⟨_, k, flp_flp x⟩))
  have fs : ∀ x, x ∈ s → flp x ∈ s := fun x hx => by
    rcases mem_union.1 hx with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h; rw [flp_flp]; exact mem_union_left _ hy
  refine ⟨s, i1, i2, ?_⟩
  rw [(two_sum hl hμ (fun x _ => g0 x) i1 i2).2, (two_sum hl hμ (fun x _ => g0 x) i1 (h := fun y => h (refl3 y)) i3).2, ← sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∑ y ∈ s, a ^ 3 * f (fun i => a * x i) * (a ^ 3 * h (refl3 fun i => a * y i)) * S2 μ x y = ∑ y ∈ s, a ^ 3 * f (fun i => a * x i) * (a ^ 3 * h fun i => a * y i) * S2 μ x (flp y) := by
    refine Finset.sum_bij' (fun y _ => flp y) (fun y _ => flp y) fs fs (fun y _ => flp_flp y) (fun y _ => flp_flp y) fun y _ => ?_
    rw [flp_pt, flp_flp]
  rw [this, ← sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma A2_fold (hl : 0 < l) (a0 : 0 < a) (hμ : St hl b γ (fun _ => True) μ) (g0 : ∀ x, 0 ≤ γ x) (gU : ∀ x, γ x ≤ U) (gs : ∀ x, γ (flp x) = γ x) (kf : HasCompactSupport f) (kh : HasCompactSupport h)
    (of : ∀ y : Fin 4 → ℝ, y 3 ≤ 0 → f y = 0) (oh : ∀ y : Fin 4 → ℝ, y 3 ≤ 0 → h y = 0) (f0 : ∀ y, 0 ≤ f y) (h0 : ∀ y, 0 ≤ h y) : 0 ≤ A2 μ a f h - A2 μ a f (fun y => h (refl3 y)) := by
  obtain ⟨s, -, -, e⟩ := A2_refl hl a0 hμ g0 kf kh oh
  rw [e]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  by_cases hx : HS x
  · by_cases hy : HS y
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (f0 _)) (mul_nonneg (by positivity) (h0 _))) (sub_nonneg.2 (fold_pot hl hμ g0 gU gs hx hy))
    · rw [ins_zero a0 oh hy]; simp
  · rw [ins_zero a0 of hx]; simp

/-- The shift by `s` in direction `3`. -/
def up3 (s : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ := y + Pi.single 3 s

lemma up3_pt (k : ℤ) (x : Z4) : up3 (a * k) (fun i => a * (x i : ℝ)) = fun i => a * (sft k x i : ℝ) := by
  unfold up3
  ext i; by_cases h : i = 3
  · subst h; rw [Pi.add_apply, Pi.single_eq_same, sft3]; push_cast; ring
  · rw [Pi.add_apply, Pi.single_eq_of_ne h, sfti k x h, add_zero]

lemma up3_homeo (s : ℝ) (kf : HasCompactSupport f) : HasCompactSupport fun y => f (up3 s y) := kf.comp_homeomorph (Homeomorph.addRight (Pi.single 3 s))

/-- **The half-space from below**: `⟨φ(f)φ(h)⟩` in the half-space is at least the difference `⟨φ(f_s)φ(h_s)⟩ - ⟨φ(f_s)φ(θh_s)⟩` on `ℤ⁴`, where `f_s(y) = f(y + s e₃)` with `s = a k`, and the supports are in `{y₃ > s}`. -/
theorem A2_low (hl : 0 < l) (a0 : 0 < a) {k : ℤ} (k0 : 0 ≤ k) (hσ : St hl b γ' HS σ) (hμ : St hl b γ (fun _ => True) μ) (g0 : ∀ x, 0 ≤ γ x) (gU : ∀ x, γ x ≤ U) (gs : ∀ x, γ (flp x) = γ x)
    (g0' : ∀ x, HS x → 0 ≤ γ' x) (gU' : ∀ x, HS x → γ' x ≤ U) (le : ∀ x, HS x → γ' (sft k x) ≤ γ x) (kf : HasCompactSupport f) (kh : HasCompactSupport h)
    (of : ∀ y : Fin 4 → ℝ, y 3 ≤ a * k → f y = 0) (oh : ∀ y : Fin 4 → ℝ, y 3 ≤ a * k → h y = 0) (f0 : ∀ y, 0 ≤ f y) (h0 : ∀ y, 0 ≤ h y) :
    A2 μ a (fun y => f (up3 (a * k) y)) (fun y => h (up3 (a * k) y)) - A2 μ a (fun y => f (up3 (a * k) y)) (fun y => h (up3 (a * k) (refl3 y))) ≤ A2 σ a f h := by
  classical
  have u3 : ∀ y : Fin 4 → ℝ, up3 (a * k) y 3 = y 3 + a * k := fun y => by unfold up3; simp
  have of' : ∀ y : Fin 4 → ℝ, y 3 ≤ 0 → f (up3 (a * k) y) = 0 := fun y hy => of _ (by rw [u3]; linarith)
  have oh' : ∀ y : Fin 4 → ℝ, y 3 ≤ 0 → h (up3 (a * k) y) = 0 := fun y hy => oh _ (by rw [u3]; linarith)
  obtain ⟨s, h1, h2, e⟩ := A2_refl hl a0 hμ g0 (up3_homeo (a * k) kf) (up3_homeo (a * k) kh) oh'
  have e : A2 μ a (fun y => f (up3 (a * k) y)) (fun y => h (up3 (a * k) y)) - A2 μ a (fun y => f (up3 (a * k) y)) (fun y => h (up3 (a * k) (refl3 y))) = _ := e
  rw [e]
  have o1 : ∀ x ∉ s.map (sft k).toEmbedding, f (fun i => a * x i) = 0 := fun x hx => by
    have := h1 ((sft k).symm x) fun q => hx (mem_map.2 ⟨_, q, (sft k).apply_symm_apply x⟩)
    rw [up3_pt, (sft k).apply_symm_apply] at this; exact this
  have o2 : ∀ x ∉ s.map (sft k).toEmbedding, h (fun i => a * x i) = 0 := fun x hx => by
    have := h2 ((sft k).symm x) fun q => hx (mem_map.2 ⟨_, q, (sft k).apply_symm_apply x⟩)
    rw [up3_pt, (sft k).apply_symm_apply] at this; exact this
  rw [(two_sum hl hσ g0' o1 o2).2, sum_map]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sum_map]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hx : HS x
  · by_cases hy : HS y
    · simp only [up3_pt]
      exact mul_le_mul_of_nonneg_left (refl_pot hl k0 hσ hμ g0 gU gs g0' gU' le hx hy) (mul_nonneg (mul_nonneg (by positivity) (f0 _)) (mul_nonneg (by positivity) (h0 _)))
    · have z := ins_zero (f := fun y => h (up3 (a * k) y)) a0 oh' hy
      have z' := z
      simp only [up3_pt] at z'
      simp only [z]
      show _ ≤ a ^ 3 * _ * (a ^ 3 * h fun i => a * (sft k y i : ℝ)) * _
      rw [z']; simp
  · have z := ins_zero (f := fun y => f (up3 (a * k) y)) a0 of' hx
    have z' := z
    simp only [up3_pt] at z'
    simp only [z]
    show _ ≤ a ^ 3 * (f fun i => a * (sft k x i : ℝ)) * _ * _
    rw [z']; simp

end RealTime.AdsM
