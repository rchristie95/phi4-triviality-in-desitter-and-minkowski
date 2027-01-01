import RealTime.AdsTPos
import RealTime.AdsTMat
import RealTime.AdsTForm
import DSTriviality.LightLim
import DSTriviality.GreenUniq

/-!
# The free field of mass `M² = Δ(Δ - 3)`, `Δ > 1/2`, on the half-space

`half_green`: the covariance `covD g`, for `g` with `IsGreen (α + 1) g` and `α > -1/2`, satisfies `HalfCov`.  It is a limit of covariances of Gaussian lattice fields in boxes (`GreenLimit`), which are
nonnegative and reflection positive (`mat_rp`).
-/

open Filter Topology MeasureTheory
open Finset hiding dens
open FlatTriviality DSTriviality.OS Light

namespace RealTime.AdsT

/-! ### The lattice fields in boxes -/

section box
variable (α : ℝ) (N : ℕ)

lemma mem_hlf {x : Site} : x ∈ half N ↔ (∀ i, -(N : ℤ) ≤ x i ∧ x i ≤ N) ∧ 0 < x 3 := by
  unfold half cube
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

lemma form_symm (x y : half N) : formK α N x y = formK α N y x := by
  have a : formK α N = Matrix.diagonal (fun x : half N => siteW α x) - adj N := form_eq α N
  have h := (free_box α N).sym.apply x y
  rw [a, Matrix.sub_apply, Matrix.sub_apply, h]
  congr 1
  by_cases k : x = y
  · rw [k]
  · rw [Matrix.diagonal_apply_ne _ k, Matrix.diagonal_apply_ne _ (Ne.symm k)]

lemma form_psd (z : half N → ℝ) : 0 ≤ ∑ x, ∑ y, formK α N x y * z x * z y := by
  obtain ⟨κ, κ0, h⟩ := (free_box α N).gap
  have h := h z
  have n0 := mul_nonneg κ0.le (DSTriviality.PhiFour.nsq_nonneg z)
  have e : ∑ x, ∑ y, formK α N x y * z x * z y = 2 * (1 / 2 * ∑ x : half N, siteW α x * z x ^ 2 - DSTriviality.PhiFour.pair (adj N) z) := by
    rw [form_eq]
    unfold DSTriviality.PhiFour.pair
    simp only [Matrix.sub_apply, sub_mul, sum_sub_distrib]
    have : ∀ x : half N, ∑ y, Matrix.diagonal (fun x : half N => siteW α x) x y * z x * z y = siteW α x * z x ^ 2 := fun x => by
      rw [sum_eq_single x (fun y _ h => by rw [Matrix.diagonal_apply_ne _ (Ne.symm h)]; ring) (by simp), Matrix.diagonal_apply_eq]; ring
    simp only [this]; ring
  rw [e]; linarith

lemma form_inv (x z : half N) : ∑ y, formK α N x y * greenC α N y z = if x = z then 1 else 0 := by
  have h := (free_box α N).inv
  rw [← form_eq, mul_eq_one_comm] at h
  have := congrFun (congrFun h x) z
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

lemma green_symm (x y : half N) : greenC α N x y = greenC α N y x := by
  have h : (formK α N).transpose = formK α N := Matrix.ext fun x y => form_symm α N y x
  have : (greenC α N).transpose = greenC α N := by unfold greenC; rw [Matrix.transpose_nonsing_inv, h]
  exact (congrFun (congrFun this x) y).symm

/-- The reflection of the box. -/
def boxR : half N ≃ half N :=
  have h : ∀ x : half N, latSym 1 (Function.update 1 0 (-1)) x ∈ half N := fun x => by
    have hx := (mem_hlf N).1 x.2
    refine (mem_hlf N).2 ⟨fun i => ?_, ?_⟩
    · change _ ≤ ((Function.update (1 : Fin 4 → ℤˣ) 0 (-1) i : ℤˣ) : ℤ) * x.1 i ∧ ((Function.update (1 : Fin 4 → ℤˣ) 0 (-1) i : ℤˣ) : ℤ) * x.1 i ≤ _
      have := hx.1 i
      by_cases hi : i = 0
      · subst hi; simp; omega
      · simpa [Function.update_of_ne hi] using this
    · change 0 < ((Function.update (1 : Fin 4 → ℤˣ) 0 (-1) 3 : ℤˣ) : ℤ) * x.1 3
      simpa using hx.2
  have i : ∀ x : Site, latSym 1 (Function.update 1 0 (-1)) (latSym 1 (Function.update 1 0 (-1)) x) = x := fun x => by
    ext i
    change ((Function.update (1 : Fin 4 → ℤˣ) 0 (-1) i : ℤˣ) : ℤ) * (((Function.update (1 : Fin 4 → ℤˣ) 0 (-1) i : ℤˣ) : ℤ) * x i) = x i
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  ⟨fun x => ⟨_, h x⟩, fun x => ⟨_, h x⟩, fun x => Subtype.ext (i x), fun x => Subtype.ext (i x)⟩

lemma boxR_zero (x : half N) : (boxR N x).1 0 = -x.1 0 := by
  change ((Function.update (1 : Fin 4 → ℤˣ) 0 (-1) 0 : ℤˣ) : ℤ) * x.1 0 = _; simp

lemma boxR_ne (x : half N) {i : Fin 4} (hi : i ≠ 0) : (boxR N x).1 i = x.1 i := by
  change ((Function.update (1 : Fin 4 → ℤˣ) 0 (-1) i : ℤˣ) : ℤ) * x.1 i = _; simp [Function.update_of_ne hi]

lemma boxR_inv (x : half N) : boxR N (boxR N x) = x := (boxR N).right_inv x

/-- **The Gaussian lattice field in the box is reflection positive.** -/
theorem green_rp {c : half N → ℝ} (hc : ∀ x, x.1 0 < 0 → c x = 0) : 0 ≤ ∑ x, ∑ y, c x * c y * greenC α N (boxR N x) y := by
  have far : ∀ x y : half N, 0 < x.1 0 → 0 < y.1 0 → ¬ nbr x.1 (boxR N y).1 := fun x y hx hy h => by
    have := single_le_sum (f := fun i => (x.1 i - (boxR N y).1 i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin 4))
    rw [show ∑ i, (x.1 i - (boxR N y).1 i).natAbs = 1 from h, boxR_zero] at this; omega
  have dif : ∀ x y : half N, 0 < x.1 0 → 0 < y.1 0 → x ≠ boxR N y := fun x y hx hy h => by
    have := congrArg (fun z : half N => z.1 0) h
    rw [boxR_zero] at this; omega
  have z : ∀ x y : half N, 0 < x.1 0 → 0 < y.1 0 → formK α N x (boxR N y) = 0 := fun x y hx hy => by
    unfold formK; rw [ite_eq_right (dif x y hx hy), ite_eq_right (far x y hx hy)]
  refine mat_rp (form_symm α N) (form_psd α N) (form_inv α N) (boxR N) (boxR_inv N) (fun x y => ?_) (fun x => 0 < x.1 0) (fun x h h' => ?_) (fun x y hx hy _ => z x y hx hy) (fun x hx => (z x x hx hx).le) fun x hx => hc x ?_
  · have n : nbr (boxR N x).1 (boxR N y).1 ↔ nbr x.1 y.1 := nbr_lat _ _ x.1 y.1
    have s : siteW α (boxR N x).1 = siteW α x.1 := by unfold siteW; rw [boxR_ne N x (by decide : (3 : Fin 4) ≠ 0)]
    unfold formK
    by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left (congrArg _ e), s]
    · rw [ite_eq_right e, ite_eq_right fun h => e ((boxR N).injective h)]
      by_cases k : nbr x.1 y.1
      · rw [ite_eq_left k, ite_eq_left (n.2 k)]
      · rw [ite_eq_right k, ite_eq_right fun h => k (n.1 h)]
  · rw [boxR_zero] at h'
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i = 0
    · subst hi; rw [boxR_zero]; omega
    · exact boxR_ne N x hi
  · rw [boxR_zero] at hx; omega

end box

/-! ### The limit -/

/-- The weights of `GreenLimit`. -/
noncomputable def wg (a : ℝ) (f : HTest) (x : Site) : ℝ := a ^ 4 * (pt a x 3 ^ 4)⁻¹ * f.1 (pt a x) * (pt a x 3 / a)

/-- The covariance of the smeared lattice field. -/
noncomputable def Ag (α a : ℝ) (N : ℕ) (f h : HTest) : ℝ := ∑ x : half N, ∑ y : half N, wg a f x * wg a h y * greenC α N x y

theorem half_greenA {α : ℝ} (hα : -(1 / 2) < α) : HalfCov (covD (greenA α)) := by
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ha
  set N : ℕ → ℕ := fun n => (n + 1) ^ 2 with hN
  have a0 : ∀ n, 0 < a n := fun n => by positivity
  have B : Boxes a N := ⟨a0, tendsto_one_div_add_atTop_nhds_zero_nat, by
    have : (fun n => a n * (N n : ℝ)) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n; simp only [ha, hN]; push_cast; field_simp
    rw [this]; exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop⟩
  have lim : ∀ f h : HTest, Tendsto (fun n => Ag α (a n) (N n) f h) atTop (𝓝 (covD (greenA α) f h)) := fun f h => (green_limit_all hα).2 a N B f.1 h.1 (inside f) (inside h)
  have w0 : ∀ n (f : HTest), (∀ y, 0 ≤ f.1 y) → ∀ x : half (N n), 0 ≤ wg (a n) f x := fun n f hf x => by
    have x3 : (0 : ℝ) < x.1 3 := by exact_mod_cast ((mem_hlf _).1 x.2).2
    have := a0 n
    have := hf (pt (a n) x)
    have : 0 < pt (a n) x 3 := mul_pos (a0 n) x3
    unfold wg; positivity
  refine halfcov_of (fun f g => ?_) (fun f g h => ?_) (fun c f g => ?_) (fun f => ?_) (covD_transl _) (covD_cube _) (fun f hf => ?_) fun f g hf hg => ?_
  · refine tendsto_nhds_unique (lim f g) ((lim g f).congr fun n => ?_)
    unfold Ag; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [green_symm]; ring
  · refine tendsto_nhds_unique (lim _ h) (((lim f h).add (lim g h)).congr fun n => ?_)
    unfold Ag; rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by unfold wg; rw [add_val]; ring
  · refine tendsto_nhds_unique (lim _ g) (((lim f g).const_mul c).congr fun n => ?_)
    unfold Ag; rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by unfold wg; rw [smul_val]; ring
  · exact ge_of_tendsto' (lim f f) fun n => mat_psd (form_psd α _) (form_inv α _) fun x => wg (a n) f x
  · refine ge_of_tendsto' (lim _ f) fun n => ?_
    have := green_rp α (N n) (c := fun x => wg (a n) f x) fun x hx => by
      have : f.1 (pt (a n) x) = 0 := by
        by_contra k
        have x0 : (x.1 0 : ℝ) < 0 := by exact_mod_cast hx
        have k := hf _ k
        unfold pt at k
        nlinarith [a0 n]
      unfold wg; rw [this]; ring
    refine this.trans_eq ?_
    unfold Ag
    rw [← Equiv.sum_comp (boxR (N n)) fun x => ∑ y : half (N n), wg (a n) (trefl f) x * wg (a n) f y * greenC α (N n) x y]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have e : wg (a n) (trefl f) (boxR (N n) x) = wg (a n) f x := by
      have e3 : pt (a n) (boxR (N n) x) 3 = pt (a n) x 3 := by unfold pt; rw [boxR_ne _ _ (by decide)]
      have ef : (trefl f).1 (pt (a n) (boxR (N n) x)) = f.1 (pt (a n) x) := by
        rw [trefl_val]; congr 1; ext i
        by_cases hi : i = 0
        · subst hi; rw [Function.update_self]; unfold pt; rw [boxR_zero]; push_cast; ring
        · rw [Function.update_of_ne hi]; unfold pt; rw [boxR_ne _ _ hi]
      unfold wg; rw [e3, ef]
    rw [e]
  · exact ge_of_tendsto' (lim f g) fun n => sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (w0 n f hf x) (w0 n g hg y)) (green_nn α x y)

/-- The function `g` matters only on `(1, ∞)`. -/
lemma covD_congr {g g' : ℝ → ℝ} (h : ∀ d, 0 < d → g (Real.cosh d) = g' (Real.cosh d)) : covD g = covD g' := by
  funext f k
  unfold covD
  refine integral_congr_ae ?_
  filter_upwards [diag_null] with z hz
  unfold dens
  by_cases hf : f.1 z.1 = 0
  · rw [hf]; ring
  by_cases hk : k.1 z.2 = 0
  · rw [hk]; ring
  have c := coshD_gt (f.2 (subset_tsupport _ hf)) (k.2 (subset_tsupport _ hk)) hz
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ Real.cosh d = coshD z.1 z.2 := by
    have q := Real.cosh_arcosh c.le
    refine ⟨Real.arcosh (coshD z.1 z.2), ?_, q⟩
    refine lt_of_le_of_ne (Real.arcosh_nonneg c.le) fun e => ?_
    rw [← e, Real.cosh_zero] at q; exact c.ne q
  rw [← hd, h d d0]

lemma covD_eq {α : ℝ} (hα : -(1 / 2) < α) {g : ℝ → ℝ} (hg : IsGreen (α + 1) g) : covD g = covD (greenA α) := covD_congr ((greenA_only hα).2 g hg)

/-- **The free field of mass `M² = Δ(Δ - 3)`, `Δ = α + 1 > 1/2`**, on the half-space. -/
theorem half_green {α : ℝ} (hα : -(1 / 2) < α) {g : ℝ → ℝ} (hg : IsGreen (α + 1) g) : HalfCov (covD g) := by rw [covD_eq hα hg]; exact half_greenA hα

lemma greenA_cont {α : ℝ} (hα : -(1 / 2) < α) {c : ℝ} (hc : 1 < c) : ContinuousAt (greenA α) c := by
  have h := (FL_der (α := α) (by linarith) (by linarith : 0 < 1 + α) (by linarith : 2 < 2 * c)).continuousAt
  have : ContinuousAt (fun c => FL α (1 + α) (2 * c) 1) c := ContinuousAt.comp (f := fun c : ℝ => 2 * c) h (by fun_prop)
  exact this.const_mul _

/-- It has particles: `covD g (θ f) f > 0`. -/
theorem green_particle {α : ℝ} (hα : -(1 / 2) < α) {g : ℝ → ℝ} (hg : IsGreen (α + 1) g) {f : HTest} (h0 : ∀ y, 0 ≤ f.1 y) (hp : PosT f) (ne : ∃ y, f.1 y ≠ 0) : 0 < covD g (trefl f) f := by
  rw [covD_eq hα hg]
  exact covD_pos (fun _ hc => greenA_cont hα hc) (fun _ hc => greenA_pos hα hc) (half_greenA hα) h0 hp ne

end RealTime.AdsT
