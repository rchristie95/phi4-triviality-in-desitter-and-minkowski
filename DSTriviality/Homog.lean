module

public import DSTriviality.SrcPath
public import DSTriviality.MagCore

/-!
# The magnetization in a finite homogeneous system

Spins on a finite set with couplings `M - s Q` and a uniform field `h`, such that a group of permutations acts transitively and preserves `M` and `Q`.
`Hom.mag`: the magnetization has the properties `MagCore.Mag`.  `mg_lip`: how it grows when `s` becomes negative.
-/

@[expose] public section

open MeasureTheory Filter Topology Real
open scoped NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Src

open Spin PhiFour


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Generalities -/

/-- `⟨φ_y; φ_u φ_v⟩`. -/
noncomputable def ct3 (ν : Measure (ι → ℝ)) (y u v : ι) : ℝ := ∫ φ, φ y * (φ u * φ v) ∂ν - (∫ φ, φ y ∂ν) * ∫ φ, φ u * φ v ∂ν

lemma ct3_eq (ν : Measure (ι → ℝ)) (y u v : ι) : ct3 ν y u v = k3 ν y u v + mn ν v * cv ν y u + mn ν u * cv ν y v := by
  unfold ct3 k3 mn cv; ring

lemma st_evl {ρ : Measure ℝ} (hρ : Law ρ) (K : Matrix ι ι ℝ) (h : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    ∫ φ, f φ ∂st ρ K h = ev ρ K (fun φ => f φ * exp (lin h φ)) / ev ρ K fun φ => exp (lin h φ) := by
  have e : ∀ φ : ι → ℝ, exp (pair K φ + lin h φ) = exp (lin h φ) * exp (pair K φ) := fun φ => by rw [add_comm, exp_add]
  rw [st_val]
  simp only [e, ← mul_assoc]
  exact (div_div_div_cancel_right₀ (Spin.Z_pos hρ K).ne' _ _).symm

lemma mn_zero {ρ : Measure ℝ} (hρ : Law ρ) (K : Matrix ι ι ℝ) (x : ι) : mn (st ρ K 0) x = 0 := by
  have := mX_zero hρ K (Pi.single x 1)
  unfold mX at this
  rw [zero_smul] at this
  rw [← this]
  unfold mn lin
  simp [Pi.single_apply]

/-- Griffiths' inequality in a field. -/
lemma ct3_nonneg {ρ : Measure ℝ} (hρ : Law ρ) {K : Matrix ι ι ℝ} (h0 : ∀ x y, x ≠ y → 0 ≤ K x y) {h : ι → ℝ} (n0 : ∀ x, 0 ≤ h x) (y u v : ι) :
    0 ≤ ct3 (st ρ K h) y u v := by
  have := st_prob hρ K h
  have a := two_pos hρ h0 (fun _ _ => le_rfl) n0 (fun _ => le_rfl) ((Pos.coord (u, (0 : Fin 2))).mul ((Pos.coord (y, 1)).mul (Pos.coord (v, 1))))
  have b := two_pos hρ h0 (fun _ _ => le_rfl) n0 (fun _ => le_rfl) ((Pos.coord (v, (0 : Fin 2))).mul ((Pos.coord (y, 1)).mul (Pos.coord (u, 1))))
  rw [mean_sdd (st_gauss hρ K h)] at a b
  have e1 : ∫ φ : ι → ℝ, φ u * (φ y * φ v) ∂st ρ K h = ∫ φ, φ y * (φ u * φ v) ∂st ρ K h := by congr 1; ext φ; ring
  have e2 : ∫ φ : ι → ℝ, φ v * (φ y * φ u) ∂st ρ K h = ∫ φ, φ y * (φ u * φ v) ∂st ρ K h := by congr 1; ext φ; ring
  have c1 : ∀ a b : ι, ∫ φ : ι → ℝ, φ a * φ b ∂st ρ K h = ∫ φ, φ b * φ a ∂st ρ K h := fun a b => by congr 1; ext φ; ring
  rw [e1, c1 u y] at a
  rw [e2, c1 v y, c1 v u] at b
  unfold ct3
  linarith

/-- The derivative of an expectation along the couplings. -/
lemma st_derivK {ρ : Measure ℝ} (hρ : Law ρ) (M Q : Matrix ι ι ℝ) (h : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ φ, f φ ∂st ρ (M + s • Q) h)
      (1 / 2 * ∑ u, ∑ v, Q u v * (∫ φ, f φ * (φ u * φ v) ∂st ρ (M + s • Q) h - (∫ φ, f φ ∂st ρ (M + s • Q) h) * ∫ φ, φ u * φ v ∂st ρ (M + s • Q) h)) s := by
  set B := |s| + 1 + ‖h‖
  have hs : s ∈ Set.Ioo (s - 1) (s + 1) := ⟨by linarith, by linarith⟩
  have nh := norm_nonneg h
  have p := fun {f : (ι → ℝ) → ℝ} (hf : Tm nsq f) => num_path hρ M Q hf (H := fun _ => h) (H' := fun _ => 0) (a := s - 1) (b := s + 1) (B := B) (fun t _ => hasDerivAt_const t h)
    (fun t ht => by
      have := abs_sub_abs_le_abs_sub t s
      have k : |t - s| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [B]; linarith) (fun t _ => by simp only [B]; linarith [abs_nonneg s]) (fun t _ => by rw [norm_zero]; positivity) hs
  have a := p hf
  have b := p (Tm.const 1)
  simp only [one_mul] at b
  have z := zz_pos hρ (M + s • Q) h
  have l0 : ∀ φ : ι → ℝ, lin (0 : ι → ℝ) φ = 0 := fun φ => by simp [lin]
  simp only [l0, add_zero, ex] at a b
  have d := a.div b z.ne'
  have e : ∀ g : (ι → ℝ) → ℝ, Tm nsq g → 1 / 2 * ∑ u, ∑ v, Q u v * ∫ φ, g φ * (φ u * φ v) ∂st ρ (M + s • Q) h
      = (∫ φ, g φ * pair Q φ * exp (pair (M + s • Q) φ + lin h φ) ∂Spin.free ι ρ) / ∫ φ, exp (pair (M + s • Q) φ + lin h φ) ∂Spin.free ι ρ := fun g hg => by
    rw [← st_val]
    have i : ∀ u v, Integrable (fun φ : ι → ℝ => Q u v * (g φ * (φ u * φ v))) (st ρ (M + s • Q) h) := fun u v =>
      (st_int hρ _ _ (hg.mul ((tm_coord u).mul (tm_coord v)))).const_mul _
    have k : ∀ φ : ι → ℝ, g φ * pair Q φ = 1 / 2 * ∑ u, ∑ v, Q u v * (g φ * (φ u * φ v)) := fun φ => by
      unfold PhiFour.pair
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [k]
    rw [integral_const_mul, integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => i u v]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun v _ => i u v]
    exact Finset.sum_congr rfl fun v _ => (integral_const_mul _ _).symm
  have e1 := e f hf
  have e2 := e (fun _ => 1) (Tm.const 1)
  simp only [one_mul] at e2
  have g : (fun s : ℝ => ∫ φ, f φ ∂st ρ (M + s • Q) h) = fun s : ℝ => (∫ φ, f φ * exp (pair (M + s • Q) φ + lin h φ) ∂Spin.free ι ρ) / ∫ φ, exp (pair (M + s • Q) φ + lin h φ) ∂Spin.free ι ρ :=
    funext fun s => st_val _ _ _
  rw [g]
  refine d.congr_deriv ?_
  have s1 : 1 / 2 * ∑ u, ∑ v, Q u v * (∫ φ, f φ * (φ u * φ v) ∂st ρ (M + s • Q) h - (∫ φ, f φ ∂st ρ (M + s • Q) h) * ∫ φ, φ u * φ v ∂st ρ (M + s • Q) h)
      = 1 / 2 * ∑ u, ∑ v, Q u v * ∫ φ, f φ * (φ u * φ v) ∂st ρ (M + s • Q) h
        - (∫ φ, f φ ∂st ρ (M + s • Q) h) * (1 / 2 * ∑ u, ∑ v, Q u v * ∫ φ, φ u * φ v ∂st ρ (M + s • Q) h) := by
    rw [mul_left_comm, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [s1, e1, e2, st_val]
  field_simp

/-! ### Homogeneous systems -/

/-- The couplings `M - s Q`. -/
def Ks (M Q : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ := M + (-s) • Q

/-- The state in the uniform field `h`. -/
noncomputable def us (ρ : Measure ℝ) (M Q : Matrix ι ι ℝ) (s h : ℝ) : Measure (ι → ℝ) := st ρ (Ks M Q s) fun _ => h

/-- The magnetization, its first two derivatives in the field, and the derivative in `-s`. -/
noncomputable def mg (ρ : Measure ℝ) (M Q : Matrix ι ι ℝ) (o : ι) (s h : ℝ) : ℝ := mn (us ρ M Q s h) o
noncomputable def mg1 (ρ : Measure ℝ) (M Q : Matrix ι ι ℝ) (o : ι) (s h : ℝ) : ℝ := ∑ y, cv (us ρ M Q s h) o y
noncomputable def mg2 (ρ : Measure ℝ) (M Q : Matrix ι ι ℝ) (o : ι) (s h : ℝ) : ℝ := ∑ y, ∑ z, k3 (us ρ M Q s h) o y z
noncomputable def mgD (ρ : Measure ℝ) (M Q : Matrix ι ι ℝ) (o : ι) (s h : ℝ) : ℝ := 1 / 2 * ∑ u, ∑ v, Q u v * ct3 (us ρ M Q s h) o u v

/-- Permutations that preserve the couplings. -/
def Pres (M Q : Matrix ι ι ℝ) (σ : ι ≃ ι) : Prop := (∀ a b, M (σ a) (σ b) = M a b) ∧ ∀ a b, Q (σ a) (σ b) = Q a b

/-- The hypotheses on the couplings. -/
structure Hom (M Q : Matrix ι ι ℝ) (o : ι) (q S : ℝ) : Prop where
  tr : ∀ x, ∃ σ : ι ≃ ι, σ o = x ∧ Pres M Q σ
  Q0 : ∀ x y, 0 ≤ Q x y
  sy : ∀ x y, Q x y = Q y x
  row : ∀ x, ∑ y, Q x y ≤ q
  off : ∀ s ≤ S, ∀ x y, x ≠ y → 0 ≤ Ks M Q s x y

variable {ρ : Measure ℝ} (hρ : Law ρ) {M Q : Matrix ι ι ℝ} {o : ι} {q S : ℝ}
include hρ

/-- Expectations in a uniform field are invariant. -/
lemma us_inv {σ : ι ≃ ι} (hσ : Pres M Q σ) (s h : ℝ) (f : (ι → ℝ) → ℝ) : ∫ φ, f (fun x => φ (σ x)) ∂us ρ M Q s h = ∫ φ, f φ ∂us ρ M Q s h := by
  have k : (fun x y => Ks M Q s (σ x) (σ y)) = Ks M Q s := by
    ext x y; simp only [Ks, Matrix.add_apply, Matrix.smul_apply, hσ.1, hσ.2]
  have l : ∀ φ : ι → ℝ, lin (fun _ => h) φ = lin (fun _ => h) fun x => φ (σ x) := fun φ => by
    unfold lin; exact (Equiv.sum_comp σ fun x => h * φ x).symm
  unfold us
  rw [st_evl hρ, st_evl hρ]
  have a := Spin.ev_equiv hρ σ (Ks M Q s) fun φ => f φ * exp (lin (fun _ => h) φ)
  have b := Spin.ev_equiv hρ σ (Ks M Q s) fun φ => exp (lin (fun _ => h) φ)
  rw [k] at a b
  rw [← a, ← b]
  simp only [← l]

lemma us_mn {σ : ι ≃ ι} (hσ : Pres M Q σ) (s h : ℝ) (x : ι) : mn (us ρ M Q s h) (σ x) = mn (us ρ M Q s h) x := us_inv hρ hσ s h fun φ => φ x

lemma us_cv {σ : ι ≃ ι} (hσ : Pres M Q σ) (s h : ℝ) (x y : ι) : cv (us ρ M Q s h) (σ x) (σ y) = cv (us ρ M Q s h) x y := by
  unfold cv
  rw [← us_inv hρ hσ s h fun φ => φ x * φ y, ← us_inv hρ hσ s h fun φ => φ x, ← us_inv hρ hσ s h fun φ => φ y]

lemma us_k3 {σ : ι ≃ ι} (hσ : Pres M Q σ) (s h : ℝ) (x y z : ι) : k3 (us ρ M Q s h) (σ x) (σ y) (σ z) = k3 (us ρ M Q s h) x y z := by
  unfold k3
  rw [← us_inv hρ hσ s h fun φ => φ x * φ y, ← us_inv hρ hσ s h fun φ => φ x * φ z, ← us_inv hρ hσ s h fun φ => φ y * φ z, ← us_inv hρ hσ s h fun φ => φ x,
    ← us_inv hρ hσ s h fun φ => φ y, ← us_inv hρ hσ s h fun φ => φ z, ← us_inv hρ hσ s h fun φ => φ x * (φ y * φ z)]

lemma us_ct {σ : ι ≃ ι} (hσ : Pres M Q σ) (s h : ℝ) (x y z : ι) : ct3 (us ρ M Q s h) (σ x) (σ y) (σ z) = ct3 (us ρ M Q s h) x y z := by
  unfold ct3
  rw [← us_inv hρ hσ s h fun φ => φ y * φ z, ← us_inv hρ hσ s h fun φ => φ x, ← us_inv hρ hσ s h fun φ => φ x * (φ y * φ z)]

lemma mg_dh (s h : ℝ) : HasDerivAt (mg ρ M Q o s) (mg1 ρ M Q o s h) h := by
  have e : ∀ h : ℝ, (0 + h • fun _ => 1 : ι → ℝ) = fun _ => h := fun h => by ext x; simp
  have := mn_deriv hρ (Ks M Q s) 0 (fun _ => 1) o h
  simp only [e, one_mul] at this
  exact this

lemma mg1_dh (s h : ℝ) : HasDerivAt (mg1 ρ M Q o s) (mg2 ρ M Q o s h) h := by
  have e : ∀ h : ℝ, (0 + h • fun _ => 1 : ι → ℝ) = fun _ => h := fun h => by ext x; simp
  have := HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => cv_deriv hρ (Ks M Q s) 0 (fun _ => 1) o y h
  simp only [e, one_mul] at this
  exact this

lemma mg_ds (s h : ℝ) : HasDerivAt (fun s => mg ρ M Q o s h) (-mgD ρ M Q o s h) s := by
  have := (st_derivK hρ M Q (fun _ => h) (tm_coord o) (-s)).comp s (hasDerivAt_neg s)
  refine this.congr_deriv ?_
  rw [mul_neg_one]; rfl

lemma mgD_cont (s : ℝ) : Continuous (mgD ρ M Q o s) := by
  have e : ∀ h : ℝ, (0 + h • fun _ => 1 : ι → ℝ) = fun _ => h := fun h => by ext x; simp
  have c : ∀ {f : (ι → ℝ) → ℝ}, Tm nsq f → Continuous fun h => ∫ φ, f φ ∂us ρ M Q s h := fun {f} hf => by
    refine continuous_iff_continuousAt.2 fun h => ?_
    have := (st_deriv hρ (Ks M Q s) 0 (fun _ => 1) hf h).continuousAt
    simp only [e] at this
    exact this
  unfold mgD ct3
  refine continuous_const.mul (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => continuous_const.mul ?_)
  exact (c ((tm_coord o).mul ((tm_coord u).mul (tm_coord v)))).sub ((c (tm_coord o)).mul (c ((tm_coord u).mul (tm_coord v))))

variable (H : Hom M Q o q S) (h4 : Four ρ)
include H

lemma mn_eq (s h : ℝ) (x : ι) : mn (us ρ M Q s h) x = mg ρ M Q o s h := by
  obtain ⟨σ, rfl, p⟩ := H.tr x
  exact us_mn hρ p s h o

lemma cv_sum_eq (s h : ℝ) (x : ι) : ∑ y, cv (us ρ M Q s h) x y = mg1 ρ M Q o s h := by
  obtain ⟨σ, rfl, p⟩ := H.tr x
  unfold mg1
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun y _ => us_cv hρ p s h o y

lemma k3_sum_eq (s h : ℝ) (x : ι) : ∑ y, ∑ z, k3 (us ρ M Q s h) x y z = mg2 ρ M Q o s h := by
  obtain ⟨σ, rfl, p⟩ := H.tr x
  unfold mg2
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun z _ => us_k3 hρ p s h o y z

lemma ct_sum_eq (s h : ℝ) (x : ι) : 1 / 2 * ∑ u, ∑ v, Q u v * ct3 (us ρ M Q s h) x u v = mgD ρ M Q o s h := by
  obtain ⟨σ, rfl, p⟩ := H.tr x
  unfold mgD
  rw [← Equiv.sum_comp σ]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun z _ => by rw [us_ct hρ p s h o y z, p.2]

lemma mgD_nonneg {s h : ℝ} (hs : s ≤ S) (hh : 0 ≤ h) : 0 ≤ mgD ρ M Q o s h :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (H.Q0 _ _) (ct3_nonneg hρ (H.off s hs) (fun _ => hh) _ _ _))

lemma mg_nonneg {s h : ℝ} (hs : s ≤ S) (hh : 0 ≤ h) : 0 ≤ mg ρ M Q o s h := mn_nonneg hρ (H.off s hs) (fun _ => hh) _

lemma mg1_nonneg {s h : ℝ} (hs : s ≤ S) (hh : 0 ≤ h) : 0 ≤ mg1 ρ M Q o s h := Finset.sum_nonneg fun _ _ => cv_nonneg hρ (H.off s hs) (fun _ => hh) _ _

lemma mg0 (s : ℝ) : mg ρ M Q o s 0 = 0 := mn_zero hρ (Ks M Q s) o

/-- At zero field the covariance is the two-point function. -/
lemma cv_zero (s : ℝ) (x y : ι) : cv (us ρ M Q s 0) x y = Spin.G ρ (Ks M Q s) x y := by
  unfold cv us
  have a := mn_zero hρ (Ks M Q s) x
  unfold mn at a
  change ∫ φ : ι → ℝ, φ x * φ y ∂st ρ (Ks M Q s) 0 - (∫ φ, φ x ∂st ρ (Ks M Q s) 0) * _ = _
  rw [a, zero_mul, sub_zero, st_val]
  have l0 : ∀ φ : ι → ℝ, lin (0 : ι → ℝ) φ = 0 := fun φ => by simp [lin]
  simp only [l0, add_zero]
  rfl

include h4

lemma mg2_nonpos {s h : ℝ} (hs : s ≤ S) (hh : 0 ≤ h) : mg2 ρ M Q o s h ≤ 0 :=
  Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => ghs_three hρ h4 (H.off s hs) (fun _ => hh) _ _ _

lemma mgD_le {s h : ℝ} (hs : s ≤ S) (hh : 0 ≤ h) : mgD ρ M Q o s h ≤ q * (mg ρ M Q o s h * mg1 ρ M Q o s h) := by
  set ν := us ρ M Q s h
  have m0 := mg_nonneg hρ H hs hh
  have c0 : ∀ y, 0 ≤ cv ν o y := fun y => cv_nonneg hρ (H.off s hs) (fun _ => hh) o y
  have b : ∀ u v, Q u v * ct3 ν o u v ≤ mg ρ M Q o s h * (Q u v * cv ν o u) + mg ρ M Q o s h * (Q u v * cv ν o v) := fun u v => by
    rw [ct3_eq, mn_eq hρ H, mn_eq hρ H]
    have := mul_nonpos_of_nonneg_of_nonpos (H.Q0 u v) (ghs_three hρ h4 (H.off s hs) (fun _ => hh) o u v)
    change Q u v * k3 ν o u v ≤ 0 at this
    linarith
  have s1 : ∑ u, ∑ v, Q u v * cv ν o u ≤ q * mg1 ρ M Q o s h := by
    unfold mg1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (H.row u) (c0 u)
  have s2 : ∑ u, ∑ v, Q u v * cv ν o v ≤ q * mg1 ρ M Q o s h := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) s1
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [H.sy]
  have t : ∑ u, ∑ v, Q u v * ct3 ν o u v ≤ mg ρ M Q o s h * (∑ u, ∑ v, Q u v * cv ν o u) + mg ρ M Q o s h * ∑ u, ∑ v, Q u v * cv ν o v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => b u v
  have := mul_le_mul_of_nonneg_left s1 m0
  have := mul_le_mul_of_nonneg_left s2 m0
  change 1 / 2 * ∑ u, ∑ v, Q u v * ct3 ν o u v ≤ _
  linarith

omit H h4 in
/-- The two-point function decreases in `s`. -/
lemma cv_anti (H : Hom M Q o q S) {s s' : ℝ} (hs' : s' ≤ S) (hss : s ≤ s') (o y : ι) : cv (us ρ M Q s' 0) o y ≤ cv (us ρ M Q s 0) o y := by
  have := st_prob hρ (Ks M Q s) (0 : ι → ℝ)
  have := st_prob hρ (Ks M Q s') (0 : ι → ℝ)
  have k := two_pos hρ (H.off s' hs') (K := Ks M Q s) (h := 0) (h' := 0) (fun x y => by
    have := mul_le_mul_of_nonneg_right hss (H.Q0 x y)
    simp only [Ks, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith) (fun _ => le_rfl) (fun _ => le_rfl) ((Pos.coord (o, (1 : Fin 2))).mul (Pos.coord (y, 0)))
  have b := bil (μ := st ρ (Ks M Q s) 0) (ν := st ρ (Ks M Q s') 0) (f := ![fun φ => φ o * φ y, fun φ => φ o, fun φ => φ y, fun _ => 1]) (g := ![fun _ => 1, fun φ => φ y, fun φ => -φ o, fun φ => -(φ o * φ y)])
    (by intro a; fin_cases a; exacts [st_int hρ _ _ ((tm_coord o).mul (tm_coord y)), st_int hρ _ _ (tm_coord o), st_int hρ _ _ (tm_coord y), integrable_const _])
    (by intro a; fin_cases a; exacts [integrable_const _, st_int hρ _ _ (tm_coord y), (st_int hρ _ _ (tm_coord o)).neg, (st_int hρ _ _ ((tm_coord o).mul (tm_coord y))).neg])
  have a1 := mn_zero hρ (Ks M Q s) o
  have a2 := mn_zero hρ (Ks M Q s) y
  unfold mn at a1 a2
  simp only [Fin.sum_univ_four, Matrix.cons_val, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul, a1, a2, zero_mul, add_zero, integral_neg] at b
  have e : ∀ e : (ι → ℝ) × (ι → ℝ), sd (o, 1) e * sd (y, 0) e = e.1 o * e.1 y + e.1 o * e.2 y + e.1 y * -e.2 o + -(e.2 o * e.2 y) := fun e => by
    simp only [sd, one_ne_zero, ite_false, ite_true]; ring
  simp only [e] at k
  rw [b] at k
  rw [cv_zero hρ H, cv_zero hρ H, ← cv_zero hρ H s, ← cv_zero hρ H s']
  have z : ∀ s, cv (us ρ M Q s 0) o y = ∫ φ, φ o * φ y ∂st ρ (Ks M Q s) 0 := fun s => by
    have := mn_zero hρ (Ks M Q s) o
    unfold mn at this
    change ∫ φ : ι → ℝ, φ o * φ y ∂st ρ (Ks M Q s) 0 - (∫ φ, φ o ∂st ρ (Ks M Q s) 0) * _ = _
    rw [this, zero_mul, sub_zero]
  rw [z, z]; linarith

/-- **The magnetization of a homogeneous system.** -/
theorem Hom.mag (q0 : 0 ≤ q) : MagCore.Mag S q (mg ρ M Q o) (mg1 ρ M Q o) (mg2 ρ M Q o) (mgD ρ M Q o) where
  C0n := q0
  dh s _ h := mg_dh hρ s h
  dh2 s _ h := mg1_dh hρ s h
  ds s _ h _ := mg_ds hρ s h
  cD s _ := mgD_cont hρ s
  M0 s _ := mg0 hρ H s
  chi0 s hs h hh := mg1_nonneg hρ H hs.2 hh
  chi1 s hs h hh := mg2_nonpos hρ H h4 hs.2 hh
  D0 s hs h hh := mgD_nonneg hρ H hs.2 hh
  Dle s hs h hh := mgD_le hρ H h4 hs.2 hh
  anti s hs s' hs' hss := Finset.sum_le_sum fun y _ => cv_anti hρ H hs'.2 hss o y

end DSTriviality.Src
