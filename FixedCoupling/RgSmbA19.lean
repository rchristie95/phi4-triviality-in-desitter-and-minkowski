import FixedCoupling.RgSmbA18
/-!
# P4, part 19: the average of the spins against the average of the coarse field: `smb_low`

`a²Q(r)/r⁸ ≤ 4⟨(∑βχ)²⟩` for the tent `β` at the scale `r ≥ C s`.
-/
open MeasureTheory ProbabilityTheory Filter Topology Finset
set_option linter.unusedVariables false
namespace Rg
variable {F : sm_Fam} {a t : ℝ} {k : ℕ}

/-- The law of the coarse field. -/
def smb_Law (F : sm_Fam) (a t : ℝ) : Prop := F.law a t = ((F.mu a t).prod (st_P (F.DD a))).map fun o => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2

/-- The noise only adds. -/
lemma smb_noise (B : sm_Base F) (A : smb_At F a t k) (Lw : smb_Law F a t) (h : F.Site a → ℝ) :
    ∫ φ, (∑ u, ((√(F.ra a))⁻¹ * F.kf a h u) * φ u) ^ 2 ∂F.mu a t ≤ ∫ χ, (∑ x, h x * χ x) ^ 2 ∂F.law a t := by
  have pm := (sm_mu_new B a t).prob
  set X : F.Fld a → ℝ := fun φ => ∑ u, ((√(F.ra a))⁻¹ * F.kf a h u) * φ u with hX
  set Y : EuclideanSpace ℝ (F.Site a) → ℝ := fun ζ => ∑ x, h x * ζ x with hY
  have W : nw_Wick (st_P (F.DD a)) (fun (_ : Unit) ζ => Y ζ) := (nw_wick_gauss (F.DD a)).lin (s := fun _ : Unit => univ) (w := fun _ => h)
  have Y1 : Integrable Y (st_P (F.DD a)) := by simpa using W.int 1 fun _ => ()
  have Y0 : ∫ ζ, Y ζ ∂st_P (F.DD a) = 0 := by simpa using W.eq 0 () Fin.elim0
  have Y2 : Integrable (fun ζ => Y ζ ^ 2) (st_P (F.DD a)) := by simpa [sq] using W.int 2 fun _ => ()
  have X2 : Integrable (fun φ => X φ ^ 2) (F.mu a t) := by
    have i := fun x y => (sm_mu_new B a t).int.two x y
    have e : ∀ φ : F.Fld a, X φ ^ 2 = ∑ x, ∑ y, ((√(F.ra a))⁻¹ * F.kf a h x) * ((√(F.ra a))⁻¹ * F.kf a h y) * (φ x * φ y) := fun φ => by
      rw [hX]; dsimp only; rw [sq, sum_mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    simp only [e]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (i x y).const_mul _
  have mg : Measurable fun o : F.Fld a × EuclideanSpace ℝ (F.Site a) => (F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2 := by unfold Matrix.mulVec dotProduct; fun_prop
  have ex : ∀ o : F.Fld a × EuclideanSpace ℝ (F.Site a), ∑ x, h x * ((F.kk a).mulVec ((√(F.ra a))⁻¹ • o.1) + WithLp.ofLp o.2) x = X o.1 + Y o.2 := fun o => by
    rw [hX, hY]; dsimp only
    unfold sm_Fam.kf
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring
  have ii := A.lint h 2
  have co : Continuous fun χ : F.Fld a => (∑ x, h x * χ x) ^ 2 := (smb_lin_c h).pow 2
  rw [Lw] at ii ⊢
  rw [integrable_map_measure co.aestronglyMeasurable mg.aemeasurable] at ii
  rw [integral_map mg.aemeasurable co.aestronglyMeasurable]
  simp only [Function.comp_def, ex] at ii ⊢
  rw [integral_prod _ ii]
  refine integral_mono X2 ii.integral_prod_left fun φ => ?_
  dsimp only
  have e : ∀ ζ, (X φ + Y ζ) ^ 2 = X φ ^ 2 + 2 * X φ * Y ζ + Y ζ ^ 2 := fun ζ => by ring
  simp only [e]
  rw [integral_add (f := fun ζ => X φ ^ 2 + 2 * X φ * Y ζ) ((integrable_const _).add (Y1.const_mul _)) Y2, integral_add (integrable_const _) (Y1.const_mul _), integral_const_mul, Y0, integral_const]
  simp only [probReal_univ, one_smul, mul_zero, add_zero]
  linarith [integral_nonneg (μ := st_P (F.DD a)) fun ζ => sq_nonneg (Y ζ)]

/-- **The averages of the spins are bounded by those of the coarse field.** -/
theorem smb_low (B : sm_Base F) (A : smb_At F a t k) (Lw : smb_Law F a t) {η : ℝ} (col : ∀ u : F.Site a, |∑ x, F.kk a x u - 1| ≤ η) {r : ℕ} (r1 : 1 ≤ r) (kr : k * smb_s F a ≤ r) (hr : a * r ≤ 8)
    (hθ : 81 * (k : ℝ) ^ 6 * smb_s F a / r + η ≤ 1 / 2 ^ 17) : a ^ 2 * smb_Q F a t r / (r : ℝ) ^ 8 ≤ 4 * smb_N F a t (smb_β r) ^ 2 := by
  classical
  have a0 := A.O.a0
  have ra0 : 0 < F.ra a := by linarith [A.O.r1]
  have r0 : (0 : ℝ) < r := by exact_mod_cast r1
  have G0 := fun x y => sm_G2_nn B (t := t) ra0.le x y
  have Q0 := smb_Q_nn B (t := t) ra0.le r
  have η0 : 0 ≤ η := (abs_nonneg _).trans (col 0)
  have s0 : (0 : ℝ) < smb_s F a := by exact_mod_cast A.K.s1
  set θ : ℝ := 81 * (k : ℝ) ^ 6 * smb_s F a / r + η with hθd
  have θ0 : 0 ≤ θ := by positivity
  -- quadratic form
  set q : (F.Site a → ℝ) → ℝ := fun h => ∫ φ, (∑ u, ((√(F.ra a))⁻¹ * h u) * φ u) ^ 2 ∂F.mu a t with hq
  have qe : ∀ h, q h = a ^ 2 * ∑ u, ∑ v, h u * F.G2 a t u v * h v := fun h => by
    rw [hq]; dsimp only
    rw [smb_quad B, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have e : (√(F.ra a))⁻¹ * (√(F.ra a))⁻¹ = (F.ra a)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt ra0.le]
    unfold sm_Fam.G2
    calc _ = ((√(F.ra a))⁻¹ * (√(F.ra a))⁻¹) * (h u * (∫ φ, φ u * φ v ∂F.mu a t) * h v) := by ring
      _ = _ := by rw [e]; field_simp
  have q2 : ∀ h h' : F.Site a → ℝ, q (fun x => h x - h' x) ≤ 2 * q h + 2 * q h' := fun h h' => by
    have p := smb_psd B (t := t) ra0.le fun x => h x + h' x
    have e : ∑ x, ∑ y, (h x - h' x) * F.G2 a t x y * (h y - h' y) + ∑ x, ∑ y, (h x + h' x) * F.G2 a t x y * (h y + h' y) = 2 * (∑ x, ∑ y, h x * F.G2 a t x y * h y) + 2 * ∑ x, ∑ y, h' x * F.G2 a t x y * h' y := by
      simp only [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [qe, qe, qe]
    nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) p]
  set e : F.Site a → ℝ := fun u => F.kf a (smb_β r) u - smb_β r u with he
  have eb : ∀ u, |e u| ≤ ((r : ℝ) ^ 4)⁻¹ * θ := fun u => by
    have ee : e u = ∑ x, (smb_β r x - smb_β r u) * F.kk a x u + smb_β r u * (∑ x, F.kk a x u - 1) := by
      rw [he]; dsimp only; unfold sm_Fam.kf
      simp only [sub_mul, sum_sub_distrib, ← mul_sum]; ring
    have h1 : ∀ x, |(smb_β r x - smb_β r u) * F.kk a x u| ≤ if x ∈ smb_cu u (k * smb_s F a) then ((r : ℝ) ^ 4)⁻¹ * ((k * smb_s F a : ℕ) / r) * (k / (smb_s F a : ℝ) ^ 4) else 0 := fun x => by
      by_cases h : F.kk a x u = 0
      · rw [h, mul_zero, abs_zero]; split_ifs <;> positivity
      · have m := A.K.ks x u h
        rw [ite_eq_left (smb_cu_symm.1 m), abs_mul]
        exact mul_le_mul (smb_β_lip r1 m) (A.K.kb x u) (abs_nonneg _) (by positivity)
    rw [ee]
    refine (abs_add_le _ _).trans ?_
    have h2 : |∑ x, (smb_β r x - smb_β r u) * F.kk a x u| ≤ ((r : ℝ) ^ 4)⁻¹ * (81 * (k : ℝ) ^ 6 * smb_s F a / r) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h1 x).trans ?_)
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (smb_near u A.K.k1 A.K.s1) (by positivity)).trans (le_of_eq ?_)
      push_cast; field_simp
    have h3 : |smb_β r u * (∑ x, F.kk a x u - 1)| ≤ ((r : ℝ) ^ 4)⁻¹ * η := by
      rw [abs_mul, abs_of_nonneg (smb_β_nn u)]
      exact mul_le_mul (smb_β_le u) (col u) (abs_nonneg _) (by positivity)
    refine (add_le_add h2 h3).trans (le_of_eq ?_)
    rw [hθd]; ring
  have es : ∀ u, e u ≠ 0 → u ∈ smb_cu (0 : F.Site a) (3 * r) := fun u hu => by
    by_contra k0
    have h1 : smb_β r u = 0 := by
      by_contra h; exact k0 (smb_cu_mono (by omega) (smb_β_sp r1 h))
    refine hu ?_
    rw [he]; dsimp only
    rw [h1, sub_zero]; unfold sm_Fam.kf
    refine sum_eq_zero fun x _ => ?_
    by_contra h
    have h2 := smb_β_sp r1 (left_ne_zero_of_mul h)
    have h3 := A.K.ks x u (right_ne_zero_of_mul h)
    exact k0 (smb_cu_mono (by omega) (smb_cu_tri h2 h3))
  have q3 : q e ≤ a ^ 2 * smb_Q F a t r / (r : ℝ) ^ 8 / 4 := by
    have h1 := smb_ball B A.O (f := e) (by positivity) (x := 0) (R := 3 * r) (A.sd r hr) eb es
    unfold sm_Fam.GG at h1
    have h2 : q e ≤ a ^ 2 * ∑ u, ∑ v, |e u| * F.G2 a t u v * |e v| := by
      rw [qe]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (sq_nonneg a)
      calc _ ≤ |e u * F.G2 a t u v * e v| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (G0 u v)]
    have h4 : (2 * (((3 * r : ℕ) : ℝ) + r) + 1) / (r + 1) ≤ 8 := by rw [div_le_iff₀ (by positivity)]; push_cast; linarith
    have a6 : 0 < a ^ 6 := by positivity
    refine h2.trans (le_of_mul_le_mul_left ?_ a6)
    calc _ = a ^ 8 * ∑ u, ∑ v, |e u| * F.G2 a t u v * |e v| := by ring
      _ ≤ _ := h1
      _ ≤ 256 * a ^ 8 * (((r : ℝ) ^ 4)⁻¹ * (1 / 2 ^ 17) * 8 ^ 4) ^ 2 * smb_Q F a t r := by gcongr
      _ = _ := by field_simp; norm_num; ring
  have q4 : a ^ 2 * smb_Q F a t r / (r : ℝ) ^ 8 ≤ q (smb_β r) := by
    rw [qe, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    unfold smb_Q
    rw [← smb_ind, div_eq_inv_mul, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have b : ∀ u : F.Site a, ((r : ℝ) ^ 4)⁻¹ * (if u ∈ smb_cu (0 : F.Site a) r then 1 else 0) ≤ smb_β r u := fun u => by
      split_ifs with h
      · rw [smb_β_one r1 h, mul_one]
      · rw [mul_zero]; exact smb_β_nn u
    calc _ = (((r : ℝ) ^ 4)⁻¹ * (if u ∈ smb_cu (0 : F.Site a) r then 1 else 0)) * F.G2 a t u v * (((r : ℝ) ^ 4)⁻¹ * (if v ∈ smb_cu (0 : F.Site a) r then 1 else 0)) := by
          rw [show (r : ℝ) ^ 8 = r ^ 4 * r ^ 4 by ring, mul_inv]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (b u) (G0 u v)) (b v) (mul_nonneg (by positivity) (by split_ifs <;> norm_num)) (mul_nonneg (smb_β_nn u) (G0 u v))
  have q5 : q (F.kf a (smb_β r)) ≤ smb_N F a t (smb_β r) ^ 2 := by rw [smb_N_sq]; exact smb_noise B A Lw _
  have q6 := q2 (F.kf a (smb_β r)) e
  have e7 : (fun x => F.kf a (smb_β r) x - e x) = smb_β r := by funext x; rw [he]; dsimp only; ring
  rw [e7] at q6
  linarith
end Rg
