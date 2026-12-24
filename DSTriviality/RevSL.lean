module

public import DSTriviality.LocTime

/-!
# The Simon-Lieb inequality and its reversal, for finite `φ⁴` models

`J` are the couplings of a finite model, `B` a set of sites, and `K = ins J B` the couplings inside `B`.  With `X(x,y) = ∑_{z ∈ B, z' ∉ B} G_K(x,z) J(z,z') G_J(z',y)` and `x` in `B`:

* `simon_lieb`: `G_J(x,y) ≤ 1[y ∈ B] G_K(x,y) + X(x,y)`.
* `rev_simon_lieb`: `1[y ∈ B] G_K(x,y) + X(x,y) - Err ≤ G_J(x,y)`, where every term of `Err` has a factor `λ` and a sum over `B`.

The masses and couplings may depend on the site.  Both follow from the comparison principle of `LocTime.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ} {J K : Matrix ι ι ℝ} {B : Finset ι}

/-! ### Derivatives along one local time -/

/-- `F'` is minus the derivative of `F` in the local time at `x`. -/
def Dx (x : ι) (F F' : (ι → ℝ) → ℝ) : Prop :=
  ∀ (t : ι → ℝ) (s : ℝ), HasDerivAt (fun s : ℝ => F (t + Pi.single x s)) (-(F' (t + Pi.single x s))) s

lemma Dx.add {x : ι} {F F' H H' : (ι → ℝ) → ℝ} (h : Dx x F F') (k : Dx x H H') : Dx x (fun t => F t + H t) fun t => F' t + H' t := fun t s =>
  ((h t s).add (k t s)).congr_deriv (by ring)

lemma Dx.mulc {x : ι} {F F' : (ι → ℝ) → ℝ} (h : Dx x F F') (a : ℝ) : Dx x (fun t => a * F t) fun t => a * F' t := fun t s =>
  ((h t s).const_mul a).congr_deriv (by ring)

lemma Dx.sum {x : ι} {κ : Type*} (A : Finset κ) {F F' : κ → (ι → ℝ) → ℝ} (h : ∀ k, Dx x (F k) (F' k)) : Dx x (fun t => ∑ k ∈ A, F k t) fun t => ∑ k ∈ A, F' k t := fun t s =>
  (HasDerivAt.fun_sum fun k _ => h k t s).congr_deriv (by rw [Finset.sum_neg_distrib])

lemma Dx.time {x : ι} {F F' : (ι → ℝ) → ℝ} (h : Dx x F F') (v : ι) : Dx x (fun t => t v * F t) fun t => t v * F' t - (if x = v then F t else 0) := fun t s => by
  have d : HasDerivAt (fun s : ℝ => (t + Pi.single x s : ι → ℝ) v) (if x = v then 1 else 0) s := by
    have := ((hasDerivAt_id s).mul_const (if x = v then (1:ℝ) else 0)).const_add (t v)
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    by_cases hv : x = v
    · subst hv; simp
    · simp [hv, Pi.single_eq_of_ne (Ne.symm hv)]
  refine (d.mul (h t s)).congr_deriv ?_
  split_ifs <;> ring

lemma uu_Dx (hl : ∀ i, 0 < lam i) (hs : J.IsSymm) (b : ι → ℝ) (x y : ι) :
    Dx x (uu lam b J x y) fun t => (if x = y then ZT lam b J t else 0) + ∑ z, J x z * uu lam b J z y t := uu_deriv hl hs b x y

/-! ### The couplings inside `B` -/

/-- The couplings inside `B`. -/
def ins (J : Matrix ι ι ℝ) (B : Finset ι) : Matrix ι ι ℝ := fun x y => if x ∈ B ∧ y ∈ B then J x y else 0

lemma ins_nn (hJ : EntryNonneg J) : EntryNonneg (ins J B) := fun x y => by unfold ins; split_ifs; exacts [hJ x y, le_rfl]

lemma ins_symm (hs : J.IsSymm) : (ins J B).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, ins, hs.apply x y, and_comm]

lemma ins_mem {x z : ι} (hx : x ∈ B) (hz : z ∈ B) : ins J B x z = J x z := by simp [ins, hx, hz]

lemma ins_not {x z : ι} (hz : z ∉ B) : ins J B x z = 0 := by simp [ins, hz]

lemma S2_ins_le (hl : ∀ i, 0 < lam i) (hJ : EntryNonneg J) (hs : J.IsSymm) (b : ι → ℝ) (x y : ι) : S2 lam b (ins J B) x y ≤ S2 lam b J x y := by
  have h := S2_le_add hl (ins_nn (B := B) hJ) (ins_symm hs) (v := J - ins J B) (fun x y => by
    rw [Matrix.sub_apply]; unfold ins; split_ifs
    · simp
    · simpa using hJ x y) (hs.sub (ins_symm hs)) b x y
  simpa using h

/-! ### Comparison of the two factors `Z(t)` -/

lemma wI_time (hl : ∀ i, 0 < lam i) (b t : ι → ℝ) (r : ℝ) : HasDerivAt (fun r => wI lam (shb lam b (r • t)) J fun _ => 1)
    (-(wI lam (shb lam b (r • t)) J (fun _ => 1) * ∑ u, lam u * t u * S2 lam (shb lam b (r • t)) J u u)) r := by
  have W : ∀ r : ℝ, weight lam (shb lam b (r • t)) J = weight lam b (J + r • Matrix.diagonal (fun i => -(2 * lam i * t i))) := fun r => by
    rw [← Matrix.diagonal_smul, weight_diagonal]
    congr 1; ext i
    simp only [shb, Pi.smul_apply, smul_eq_mul]; ring
  have h := integral_deriv (b := b) hl J (Matrix.diagonal (fun i => -(2 * lam i * t i))) (Tame.const 1) r
  simp only [← W] at h
  refine h.congr_deriv ?_
  have P := avg_mul_pair (b := shb lam b (r • t)) hl J (Matrix.diagonal (fun i => -(2 * lam i * t i))) (Tame.const 1)
  have Z := (wI_one_pos hl (shb lam b (r • t)) J).ne'
  rw [avg_eq, div_eq_iff Z] at P
  change wI lam (shb lam b (r • t)) J (fun φ => 1 * pair (Matrix.diagonal fun i => -(2 * lam i * t i)) φ) = _
  rw [P, mul_comm, ← mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single u (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj]; ring) (by simp), Matrix.diagonal_apply_eq]
  simp only [one_mul, S2]; ring

/-- `Z_J(t)` against `Z_K(t)`, when `0 ≤ ⟨φ_v²⟩_J - ⟨φ_v²⟩_K ≤ d v` for all smaller times. -/
lemma ZT_cmp (hl : ∀ i, 0 < lam i) (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) {d : ι → ℝ}
    (h0 : ∀ r : ℝ, 0 ≤ r → ∀ v, S2 lam (shb lam b (r • t)) K v v ≤ S2 lam (shb lam b (r • t)) J v v)
    (h1 : ∀ r : ℝ, 0 ≤ r → ∀ v, t v ≠ 0 → S2 lam (shb lam b (r • t)) J v v - S2 lam (shb lam b (r • t)) K v v ≤ d v) :
    ZT lam b J t ≤ ZT lam b K t ∧ ZT lam b K t * (1 - ∑ v, lam v * t v * d v) ≤ ZT lam b J t := by
  set f : ℝ → ℝ := fun r => wI lam (shb lam b (r • t)) J fun _ => 1 with hf
  set g : ℝ → ℝ := fun r => wI lam (shb lam b (r • t)) K fun _ => 1 with hg
  have f0 : ∀ r, 0 < f r := fun r => wI_one_pos hl _ _
  have g0 : ∀ r, 0 < g r := fun r => wI_one_pos hl _ _
  set R : ℝ → ℝ := fun r => (f r / g r) * (g 0 / f 0) with hR
  have R0 : ∀ r, 0 < R r := fun r => mul_pos (div_pos (f0 r) (g0 r)) (div_pos (g0 0) (f0 0))
  have R00 : R 0 = 1 := by have := (f0 0).ne'; have := (g0 0).ne'; simp only [hR]; field_simp
  have dR : ∀ r, HasDerivAt R (-(R r * ∑ u, lam u * t u * (S2 lam (shb lam b (r • t)) J u u - S2 lam (shb lam b (r • t)) K u u))) r := fun r => by
    refine (((wI_time (J := J) hl b t r).div (wI_time (J := K) hl b t r) (g0 r).ne').mul_const (g 0 / f 0)).congr_deriv ?_
    have := (g0 r).ne'; have := (f0 0).ne'
    simp only [mul_sub, Finset.sum_sub_distrib]
    simp only [hR]
    change (-(f r * _) * g r - f r * -(g r * _)) / g r ^ 2 * (g 0 / f 0) = _
    field_simp; ring
  have n : ∀ r : ℝ, 0 ≤ r → 0 ≤ ∑ u, lam u * t u * (S2 lam (shb lam b (r • t)) J u u - S2 lam (shb lam b (r • t)) K u u) := fun r hr =>
    Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hl u).le (ht u)) (sub_nonneg.2 (h0 r hr u))
  have anti : AntitoneOn R (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun r _ => (dR r).continuousAt.continuousWithinAt) (fun r _ => (dR r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Ici] at hr
    rw [(dR r).deriv]
    exact neg_nonpos.2 (mul_nonneg (R0 r).le (n r (le_of_lt hr)))
  have R1 : ∀ r : ℝ, 0 ≤ r → R r ≤ 1 := fun r hr => by rw [← R00]; exact anti (mem_Ici.2 le_rfl) (mem_Ici.2 hr) hr
  set e := ∑ v, lam v * t v * d v with he
  have dL : ∀ r, HasDerivAt (fun r => r * e + R r) (e + -(R r * ∑ u, lam u * t u * (S2 lam (shb lam b (r • t)) J u u - S2 lam (shb lam b (r • t)) K u u))) r := fun r =>
    (((hasDerivAt_id r).mul_const e).add (dR r)).congr_deriv (by simp)
  have mono : MonotoneOn (fun r => r * e + R r) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun r _ => (dL r).continuousAt.continuousWithinAt) (fun r _ => (dL r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Ici] at hr
    have hr' : 0 ≤ r := le_of_lt hr
    rw [(dL r).deriv]
    have h2 : ∑ u, lam u * t u * (S2 lam (shb lam b (r • t)) J u u - S2 lam (shb lam b (r • t)) K u u) ≤ e := Finset.sum_le_sum fun u _ => by
      by_cases hu : t u = 0
      · simp [hu]
      · exact mul_le_mul_of_nonneg_left (h1 r hr' u hu) (mul_nonneg (hl u).le (ht u))
    have := mul_le_mul_of_nonneg_right (R1 r hr') (n r hr')
    linarith
  have m := mono (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one
  simp only [zero_mul, zero_add, one_mul, R00] at m
  have e1 : shb lam b ((1:ℝ) • t) = shb lam b t := by rw [one_smul]
  have e0 : shb lam b ((0:ℝ) • t) = b := by rw [zero_smul]; exact shb_zero b
  have key : ZT lam b J t = ZT lam b K t * R 1 := by
    have h1 := (g0 1).ne'; have h2 := (f0 0).ne'; have h3 := (g0 0).ne'
    simp only [hf, hg, e1, e0] at h1 h2 h3
    simp only [hR, hf, hg, e1, e0, ZT]
    field_simp
  have P := ZT_pos hl b K t
  rw [key]
  exact ⟨by nlinarith [R1 1 zero_le_one], mul_le_mul_of_nonneg_left (by linarith) P.le⟩

/-! ### The two bounds -/

/-- `X(x,y)`. -/
noncomputable def XX (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (B : Finset ι) (x y : ι) : ℝ :=
  ∑ z ∈ B, S2 lam b (ins J B) x z * ∑ z' ∈ Bᶜ, J z z' * S2 lam b J z' y

/-- `1[y ∈ B] G_K(x,y) + X(x,y)`. -/
noncomputable def UB (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (B : Finset ι) (x y : ι) : ℝ :=
  (if y ∈ B then S2 lam b (ins J B) x y else 0) + XX lam b J B x y

/-- The source of `UB`. -/
noncomputable def src (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (B : Finset ι) (y z : ι) : ℝ :=
  (if z = y then 1 else 0) + ∑ z' ∈ Bᶜ, J z z' * S2 lam b J z' y

/-- The solution of the equation inside `B` with source `c`. -/
noncomputable def hh (lam b : ι → ℝ) (K : Matrix ι ι ℝ) (B : Finset ι) (c : ι → ℝ) (x : ι) (t : ι → ℝ) : ℝ := ∑ z ∈ B, c z * uu lam b K x z t

lemma hh_src (hl : ∀ i, 0 < lam i) (b : ι → ℝ) (x y : ι) : hh lam b (ins J B) B (src lam b J B y) x 0 = UB lam b J B x y := by
  unfold hh src UB XX
  simp only [uu_zero hl, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp [Finset.sum_ite_eq']
  · exact Finset.sum_congr rfl fun z _ => mul_comm _ _

lemma hh_deriv (hl : ∀ i, 0 < lam i) (hK : K.IsSymm) (b : ι → ℝ) (c : ι → ℝ) {x : ι} (hx : x ∈ B) :
    Dx x (hh lam b K B c x) fun t => c x * ZT lam b K t + ∑ z, K x z * hh lam b K B c z t := by
  have h : Dx x (hh lam b K B c x) fun t => ∑ w ∈ B, c w * ((if x = w then ZT lam b K t else 0) + ∑ z, K x z * uu lam b K z w t) :=
    Dx.sum B fun w => Dx.mulc (uu_Dx hl hK b x w) (c w)
  intro t s
  refine (h t s).congr_deriv ?_
  congr 1
  simp only [mul_add, Finset.sum_add_distrib, hh, Finset.mul_sum]
  congr 1
  · simp [hx]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring

lemma src_nn (hl : ∀ i, 0 < lam i) (hJ : EntryNonneg J) (b : ι → ℝ) (y z : ι) : 0 ≤ src lam b J B y z := by
  unfold src
  exact add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun z' _ => mul_nonneg (hJ _ _) (S2_nonneg hl hJ _ _))

section
variable (hl : ∀ i, 0 < lam i) (hJ : EntryNonneg J) (hs : J.IsSymm)
include hl hJ hs

lemma XX_anti (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) (x y : ι) : XX lam (shb lam b t) J B x y ≤ XX lam b J B x y := by
  refine Finset.sum_le_sum fun z _ => mul_le_mul (S2_shb_le hl (ins_nn hJ) (ins_symm hs) b ht x z) (Finset.sum_le_sum fun z' _ =>
    mul_le_mul_of_nonneg_left (S2_shb_le hl hJ hs b ht z' y) (hJ _ _)) (Finset.sum_nonneg fun z' _ => mul_nonneg (hJ _ _) (S2_nonneg hl hJ _ _)) (S2_nonneg hl (ins_nn hJ) _ _)

/-- The source of `u` on `B` against that of `hh`. -/
lemma split_J {x : ι} (hx : x ∈ B) (F : ι → ℝ) : ∑ z, J x z * F z = ∑ z ∈ B, ins J B x z * F z + ∑ z ∈ Bᶜ, J x z * F z := by
  rw [← Finset.sum_add_sum_compl B]
  congr 1
  exact Finset.sum_congr rfl fun z hz => by rw [ins_mem hx hz]

/-- **The Simon-Lieb inequality.** -/
theorem simon_lieb (b : ι → ℝ) {x : ι} (hx : x ∈ B) (y : ι) : S2 lam b J x y ≤ UB lam b J B x y := by
  have hK := ins_nn (B := B) hJ
  have sK := ins_symm (B := B) hs
  have key := cmp_time (B := B) hK
    (a := fun x t => hh lam b (ins J B) B (src lam b J B y) x t + (-1) * uu lam b J x y t)
    (a' := fun x t => (src lam b J B y x * ZT lam b (ins J B) t + ∑ z, ins J B x z * hh lam b (ins J B) B (src lam b J B y) z t)
      + (-1) * ((if x = y then ZT lam b J t else 0) + ∑ z, J x z * uu lam b J z y t))
    (fun x hx => (hh_deriv hl sK b _ hx).add (Dx.mulc (uu_Dx hl hs b x y) (-1)))
    (fun x hx t ht => ?_)
    (fun x => Dcy.add (Dcy.sum B fun z => (uu_dcy hl b _ x z).mulc _) ((uu_dcy hl b J x y).mulc (-1))) x hx 0 ⟨le_rfl, fun _ _ => rfl⟩
  · rw [hh_src hl, uu_zero hl] at key; linarith
  · rw [split_J hl hJ hs hx]
    have e1 : ∑ z, ins J B x z * hh lam b (ins J B) B (src lam b J B y) z t = ∑ z ∈ B, ins J B x z * hh lam b (ins J B) B (src lam b J B y) z t := by
      rw [← Finset.sum_add_sum_compl B, Finset.sum_eq_zero (s := Bᶜ) fun z hz => by rw [ins_not (Finset.mem_compl.1 hz), zero_mul], add_zero]
    have e2 : ∑ z ∈ B, ins J B x z * (hh lam b (ins J B) B (src lam b J B y) z t + -1 * uu lam b J z y t)
        = ∑ z ∈ B, ins J B x z * hh lam b (ins J B) B (src lam b J B y) z t - ∑ z ∈ B, ins J B x z * uu lam b J z y t := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ => by ring
    have Zc := (ZT_cmp (K := ins J B) (J := J) hl b ht.1 (d := fun v => S2 lam b J v v) (fun r hr v => S2_ins_le hl hJ hs _ v v) (fun r hr v _ => by
      have := S2_nonneg (b := shb lam b (r • t)) hl hK v v
      have := S2_time_le hl hJ hs b ht.1 hr v v
      linarith)).1
    have ZJ := (ZT_pos hl b J t).le
    have c1 : (if x = y then ZT lam b J t else 0) ≤ (if x = y then 1 else 0) * ZT lam b (ins J B) t := by split_ifs <;> simp [Zc]
    have c2 : ∑ z ∈ Bᶜ, J x z * uu lam b J z y t ≤ (∑ z ∈ Bᶜ, J x z * S2 lam b J z y) * ZT lam b (ins J B) t := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hJ x z)
      unfold uu; rw [mul_comm]
      exact mul_le_mul (S2_shb_le hl hJ hs b ht.1 z y) Zc ZJ (S2_nonneg hl hJ z y)
    rw [e1, e2]; unfold src; rw [add_mul]; linarith

/-- The excess of `⟨φ_v²⟩` over its value inside `B`. -/
lemma diag_le (b : ι → ℝ) {t : ι → ℝ} (ht : 0 ≤ t) {v : ι} (hv : v ∈ B) :
    S2 lam (shb lam b t) J v v - S2 lam (shb lam b t) (ins J B) v v ≤ XX lam b J B v v := by
  have h := simon_lieb hl hJ hs (shb lam b t) hv v
  unfold UB at h; rw [if_pos hv] at h
  linarith [XX_anti (B := B) hl hJ hs b ht v v]

lemma ZT_two (b : ι → ℝ) {t : ι → ℝ} (ht : TT B t) : ZT lam b J t ≤ ZT lam b (ins J B) t
    ∧ ZT lam b (ins J B) t * (1 - ∑ v ∈ B, lam v * t v * XX lam b J B v v) ≤ ZT lam b J t := by
  have h := ZT_cmp (K := ins J B) (J := J) hl b ht.1 (d := fun v => XX lam b J B v v) (fun r hr v => S2_ins_le hl hJ hs _ v v) (fun r hr v hv =>
    diag_le hl hJ hs b (smul_nonneg hr ht.1) (by by_contra h; exact hv (ht.2 v h)))
  have e : ∑ v, lam v * t v * XX lam b J B v v = ∑ v ∈ B, lam v * t v * XX lam b J B v v := by
    rw [← Finset.sum_add_sum_compl B, Finset.sum_eq_zero (s := Bᶜ) fun z hz => by rw [ht.2 z (Finset.mem_compl.1 hz)]; ring, add_zero]
  rwa [e] at h

omit hJ hs in
/-- The corrector: `t_v h_c + G_{K,t}(x,v) (G_K c)(v)`. -/
lemma cor_deriv (hK : K.IsSymm) (b : ι → ℝ) (c : ι → ℝ) (g : ℝ) (v : ι) {x : ι} (hx : x ∈ B) :
    Dx x (fun t => t v * hh lam b K B c x t + g * uu lam b K x v t)
      fun t => (t v * (c x * ZT lam b K t + ∑ z, K x z * hh lam b K B c z t) - (if x = v then hh lam b K B c x t else 0))
        + g * ((if x = v then ZT lam b K t else 0) + ∑ z, K x z * uu lam b K z v t) :=
  (Dx.time (hh_deriv hl hK b c hx) v).add (Dx.mulc (uu_Dx hl hK b x v) g)

lemma hh_le (b : ι → ℝ) {c : ι → ℝ} (hc : ∀ z, 0 ≤ c z) (x : ι) {t : ι → ℝ} (ht : 0 ≤ t) :
    hh lam b J B c x t ≤ ZT lam b J t * hh lam b J B c x 0 := by
  unfold hh
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [uu_zero hl, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (S2_shb_le hl hJ hs b ht x z) (ZT_pos hl _ _ _).le) (hc z)

lemma cor_sub (b : ι → ℝ) {c : ι → ℝ} (hc : ∀ z, 0 ≤ c z) (v x : ι) {t : ι → ℝ} (ht : 0 ≤ t) :
    t v * (c x * ZT lam b J t) + ∑ z, J x z * (t v * hh lam b J B c z t + hh lam b J B c v 0 * uu lam b J z v t)
      ≤ (t v * (c x * ZT lam b J t + ∑ z, J x z * hh lam b J B c z t) - (if x = v then hh lam b J B c x t else 0))
        + hh lam b J B c v 0 * ((if x = v then ZT lam b J t else 0) + ∑ z, J x z * uu lam b J z v t) := by
  have e : ∑ z, J x z * (t v * hh lam b J B c z t + hh lam b J B c v 0 * uu lam b J z v t)
      = t v * ∑ z, J x z * hh lam b J B c z t + hh lam b J B c v 0 * ∑ z, J x z * uu lam b J z v t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [e]
  have h := hh_le hl hJ hs (B := B) b hc x ht
  split_ifs with hv
  · subst hv; linarith
  · linarith

/-- The error in the reversed inequality. -/
noncomputable def Er (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (B : Finset ι) (x y : ι) : ℝ :=
  ∑ v ∈ B, lam v * XX lam b J B v v * (S2 lam b (ins J B) x v * UB lam b J B v y)
    + ∑ v ∈ B, 2 * lam v * S2 lam b J v y * (S2 lam b (ins J B) x v * XX lam b J B v v)

/-- The part of the source outside `B`. -/
noncomputable def cX (lam b : ι → ℝ) (J : Matrix ι ι ℝ) (B : Finset ι) (v z : ι) : ℝ := ∑ z' ∈ Bᶜ, J z z' * S2 lam b J z' v

lemma cX_nn (b : ι → ℝ) (v z : ι) : 0 ≤ cX lam b J B v z := Finset.sum_nonneg fun z' _ => mul_nonneg (hJ _ _) (S2_nonneg hl hJ _ _)

lemma hh_cX (b : ι → ℝ) (x v : ι) : hh lam b (ins J B) B (cX lam b J B v) x 0 = XX lam b J B x v := by
  unfold hh cX XX
  exact Finset.sum_congr rfl fun z _ => by rw [uu_zero hl, mul_comm]

lemma sum_ins (x : ι) (F : ι → ℝ) : ∑ z, ins J B x z * F z = ∑ z ∈ B, ins J B x z * F z := by
  rw [← Finset.sum_add_sum_compl B, Finset.sum_eq_zero (s := Bᶜ) fun z hz => by rw [ins_not (Finset.mem_compl.1 hz), zero_mul], add_zero]

/-- The sources: the inequality that makes the explicit function a subsolution. -/
lemma src_sub (b : ι → ℝ) {t : ι → ℝ} (ht : TT B t) (x y : ι) :
    src lam b J B y x * ZT lam b (ins J B) t * (1 - ∑ v ∈ B, lam v * XX lam b J B v v * t v)
        - ∑ v ∈ B, 2 * lam v * S2 lam b J v y * (t v * (cX lam b J B v x * ZT lam b (ins J B) t))
      ≤ (if x = y then ZT lam b J t else 0) + ∑ z ∈ Bᶜ, J x z * uu lam b J z y t := by
  obtain ⟨-, Zl⟩ := ZT_two (B := B) hl hJ hs b ht
  have e0 : ∑ v ∈ B, lam v * t v * XX lam b J B v v = ∑ v ∈ B, lam v * XX lam b J B v v * t v := Finset.sum_congr rfl fun v _ => by ring
  rw [e0] at Zl
  have XX0 : ∀ v, 0 ≤ XX lam b J B v v := fun v => by
    rw [← hh_cX hl hJ hs]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (cX_nn hl hJ hs b v z) (by rw [uu_zero hl]; exact S2_nonneg hl (ins_nn hJ) _ _)
  have e1 : 0 ≤ ∑ v ∈ B, lam v * XX lam b J B v v * t v := Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hl v).le (XX0 v)) (ht.1 v)
  set e := ∑ v ∈ B, lam v * XX lam b J B v v * t v
  have PK := ZT_pos hl b (ins J B) t
  have PJ := ZT_pos hl b J t
  set Zk := ZT lam b (ins J B) t
  set Zj := ZT lam b J t
  have e2 : ∑ v ∈ B, 2 * lam v * S2 lam b J v y * (t v * (cX lam b J B v x * Zk))
      = ∑ z ∈ Bᶜ, J x z * (Zk * ∑ v ∈ B, 2 * lam v * S2 lam b J v y * t v * S2 lam b J z v) := by
    simp only [cX, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun v _ => by ring
  have c1 : (if x = y then 1 else 0) * Zk * (1 - e) ≤ (if x = y then Zj else 0) := by split_ifs <;> simp [Zl]
  have c2 : (∑ z' ∈ Bᶜ, J x z' * S2 lam b J z' y) * Zk * (1 - e) - ∑ z ∈ Bᶜ, J x z * (Zk * ∑ v ∈ B, 2 * lam v * S2 lam b J v y * t v * S2 lam b J z v)
      ≤ ∑ z ∈ Bᶜ, J x z * uu lam b J z y t := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have r : J x z * S2 lam b J z y * Zk * (1 - e) - J x z * (Zk * ∑ v ∈ B, 2 * lam v * S2 lam b J v y * t v * S2 lam b J z v)
        = J x z * (Zk * (S2 lam b J z y * (1 - e) - ∑ v ∈ B, 2 * lam v * S2 lam b J v y * t v * S2 lam b J z v)) := by ring
    rw [r]
    refine mul_le_mul_of_nonneg_left ?_ (hJ x z)
    have g := S2_shb_ge hl hJ hs b ht.1 z y
    have e3 : 2 * ∑ w, lam w * t w * (S2 lam b J z w * S2 lam b J y w) = ∑ v ∈ B, 2 * lam v * S2 lam b J v y * t v * S2 lam b J z v := by
      rw [Finset.mul_sum, ← Finset.sum_add_sum_compl B, Finset.sum_eq_zero (s := Bᶜ) fun z hz => by rw [ht.2 z (Finset.mem_compl.1 hz)]; ring, add_zero]
      exact Finset.sum_congr rfl fun v _ => by rw [S2_symm lam b J y v]; ring
    rw [e3] at g
    have q0 : 0 ≤ ∑ v ∈ B, 2 * lam v * S2 lam b J v y * t v * S2 lam b J z v := Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (hl v).le) (S2_nonneg hl hJ _ _)) (ht.1 v)) (S2_nonneg hl hJ _ _)
    set q := ∑ v ∈ B, 2 * lam v * S2 lam b J v y * t v * S2 lam b J z v
    have G0 := S2_nonneg (b := b) hl hJ z y
    have Gt := S2_nonneg (b := shb lam b t) hl hJ z y
    unfold uu
    change _ ≤ Zj * _
    rcases le_total e 1 with h | h
    · calc Zk * (S2 lam b J z y * (1 - e) - q) ≤ Zk * ((1 - e) * S2 lam (shb lam b t) J z y) := mul_le_mul_of_nonneg_left (by nlinarith) PK.le
        _ = Zk * (1 - e) * S2 lam (shb lam b t) J z y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right Zl Gt
    · have : S2 lam b J z y * (1 - e) - q ≤ 0 := by nlinarith
      exact (mul_nonpos_of_nonneg_of_nonpos PK.le this).trans (mul_nonneg PJ.le Gt)
  rw [e2]
  unfold src
  linarith [c1, c2]

/-- **The reversed Simon-Lieb inequality.** -/
theorem rev_simon_lieb (b : ι → ℝ) {x : ι} (hx : x ∈ B) (y : ι) : UB lam b J B x y - Er lam b J B x y ≤ S2 lam b J x y := by
  have hK := ins_nn (B := B) hJ
  have sK := ins_symm (B := B) hs
  have XX0 : ∀ v, 0 ≤ XX lam b J B v v := fun v => by
    rw [← hh_cX hl hJ hs]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (cX_nn hl hJ hs b v z) (by rw [uu_zero hl]; exact S2_nonneg hl hK _ _)
  set K := ins J B with hKd
  set c0 := src lam b J B y with hc0
  let Co : (ι → ℝ) → ι → ι → (ι → ℝ) → ℝ := fun c v x t => t v * hh lam b K B c x t + hh lam b K B c v 0 * uu lam b K x v t
  let Cd : (ι → ℝ) → ι → ι → (ι → ℝ) → ℝ := fun c v x t => (t v * (c x * ZT lam b K t + ∑ z, K x z * hh lam b K B c z t) - (if x = v then hh lam b K B c x t else 0))
        + hh lam b K B c v 0 * ((if x = v then ZT lam b K t else 0) + ∑ z, K x z * uu lam b K z v t)
  have dC : ∀ c v x, x ∈ B → Dx x (Co c v x) (Cd c v x) := fun c v x hx => cor_deriv hl sK b c _ v hx
  have sC : ∀ c, (∀ z, 0 ≤ c z) → ∀ v x t, 0 ≤ t → t v * (c x * ZT lam b K t) + ∑ z, K x z * Co c v z t ≤ Cd c v x t := fun c hc v x t ht => cor_sub hl hK sK b hc v x ht
  have hhd : ∀ c x, Dcy B (hh lam b K B c x) := fun c x => Dcy.sum B fun z => (uu_dcy hl b _ x z).mulc _
  have yC : ∀ c v x, Dcy B (Co c v x) := fun c v x => ((hhd c x).time v).add ((uu_dcy hl b K x v).mulc _)
  set al : ι → ℝ := fun v => lam v * XX lam b J B v v with hal
  set be : ι → ℝ := fun v => 2 * lam v * S2 lam b J v y with hbe
  have al0 : ∀ v, 0 ≤ al v := fun v => mul_nonneg (hl v).le (XX0 v)
  have be0 : ∀ v, 0 ≤ be v := fun v => mul_nonneg (mul_nonneg two_pos.le (hl v).le) (S2_nonneg hl hJ _ _)
  have key := cmp_time (B := B) hK
    (a := fun x t => (uu lam b J x y t + (-1) * hh lam b K B c0 x t) + (∑ v ∈ B, al v * Co c0 v x t + ∑ v ∈ B, be v * Co (cX lam b J B v) v x t))
    (a' := fun x t => (((if x = y then ZT lam b J t else 0) + ∑ z, J x z * uu lam b J z y t) + (-1) * (c0 x * ZT lam b K t + ∑ z, K x z * hh lam b K B c0 z t))
      + (∑ v ∈ B, al v * Cd c0 v x t + ∑ v ∈ B, be v * Cd (cX lam b J B v) v x t))
    (fun x hx => ((uu_Dx hl hs b x y).add (Dx.mulc (hh_deriv hl sK b _ hx) (-1))).add
      ((Dx.sum B fun v => Dx.mulc (dC c0 v x hx) (al v)).add (Dx.sum B fun v => Dx.mulc (dC (cX lam b J B v) v x hx) (be v))))
    (fun x hx t ht => ?_)
    (fun x => ((uu_dcy hl b J x y).add ((hhd c0 x).mulc (-1))).add ((Dcy.sum B fun v => (yC _ v x).mulc _).add (Dcy.sum B fun v => (yC _ v x).mulc _)))
    x hx 0 ⟨le_rfl, fun _ _ => rfl⟩
  · have z0 : ∀ c v x, Co c v x 0 = S2 lam b K x v * hh lam b K B c v 0 := fun c v x => by
      change (0:ℝ) * _ + _ = _; rw [uu_zero hl]; ring
    simp only [z0, uu_zero hl, hc0, hKd, hh_src hl, hh_cX hl hJ hs] at key
    unfold Er; linarith
  · have h1 := split_J hl hJ hs hx (fun z => uu lam b J z y t)
    have s0 := src_sub (B := B) hl hJ hs b ht x y
    have a1 : ∑ v ∈ B, al v * (t v * (c0 x * ZT lam b K t) + ∑ z ∈ B, K x z * Co c0 v z t) ≤ ∑ v ∈ B, al v * Cd c0 v x t := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (by rw [← sum_ins hl hJ hs]; exact sC c0 (src_nn hl hJ b y) v x t ht.1) (al0 v)
    have a2 : ∑ v ∈ B, be v * (t v * (cX lam b J B v x * ZT lam b K t) + ∑ z ∈ B, K x z * Co (cX lam b J B v) v z t) ≤ ∑ v ∈ B, be v * Cd (cX lam b J B v) v x t :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by rw [← sum_ins hl hJ hs]; exact sC _ (cX_nn hl hJ hs b v) v x t ht.1) (be0 v)
    simp only [mul_add, Finset.sum_add_distrib] at a1 a2
    have r1 : ∀ (w : ι → ℝ) (F : ι → ι → ℝ), ∑ v ∈ B, w v * ∑ z ∈ B, K x z * F v z = ∑ z ∈ B, K x z * ∑ v ∈ B, w v * F v z := fun w F => by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun v _ => by ring
    rw [r1] at a1 a2
    have r2 : ∑ v ∈ B, al v * (t v * (c0 x * ZT lam b K t)) = c0 x * ZT lam b K t * ∑ v ∈ B, lam v * XX lam b J B v v * t v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by simp only [hal]; ring
    rw [r2] at a1
    rw [h1, sum_ins hl hJ hs]
    have lhs : ∑ z ∈ B, K x z * ((uu lam b J z y t + (-1) * hh lam b K B c0 z t) + (∑ v ∈ B, al v * Co c0 v z t + ∑ v ∈ B, be v * Co (cX lam b J B v) v z t))
        = ∑ z ∈ B, K x z * uu lam b J z y t - ∑ z ∈ B, K x z * hh lam b K B c0 z t + ∑ z ∈ B, K x z * ∑ v ∈ B, al v * Co c0 v z t
          + ∑ z ∈ B, K x z * ∑ v ∈ B, be v * Co (cX lam b J B v) v z t := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [lhs]
    linarith [a1, a2, s0]

end

end DSTriviality.PhiFour
