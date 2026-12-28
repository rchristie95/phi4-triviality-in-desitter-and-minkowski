import FixedCoupling.RgBxS3
import FixedCoupling.RgBxDecB
import DSTriviality.SphereSums
/-!
# Package B-b, part 4: the cube with a lump and any added mass `γ ≥ 0`

`bxS_dec` : `⟨φ_x X⟩ ≤ a C max(1,t)³ (1 + ⟨X²⟩) Ω(x)`, for every added mass.  `bxS_far` : the far part of `X`.  `bxS_BBI` : the error of the added mass.
-/
open MeasureTheory Finset FlatTriviality
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat DSTriviality.GS
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_pos mx)

section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι] {lam b : ι → ℝ}
/-- `⟨(h, φ)²⟩ = ∑ h mf`. -/
lemma bxS_sq (hl : ∀ i, 0 < lam i) (K : Matrix ι ι ℝ) (h : ι → ℝ) : avg lam b K (fun φ => lin h φ ^ 2) = ∑ x, h x * mf lam b K h x := by
  have e : (fun φ : ι → ℝ => lin h φ ^ 2) = fun φ => (∑ x, h x * φ x) * ∑ x, h x * φ x := by ext φ; unfold lin; ring
  rw [e, avg_two hl]
  refine sum_congr rfl fun x _ => ?_
  unfold mf
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by unfold S2; ring

/-- `⟨(h + h', φ)²⟩ ≤ 2 ⟨(h, φ)²⟩ + 2 ⟨(h', φ)²⟩`. -/
lemma bxS_sq_add (hl : ∀ i, 0 < lam i) (K : Matrix ι ι ℝ) (h h' : ι → ℝ) :
    avg lam b K (fun φ => lin (fun x => h x + h' x) φ ^ 2) ≤ 2 * avg lam b K (fun φ => lin h φ ^ 2) + 2 * avg lam b K fun φ => lin h' φ ^ 2 := by
  have t : ∀ h : ι → ℝ, Tame fun φ : ι → ℝ => lin h φ ^ 2 := fun h => tame_npow hl (tame_ln h) 2
  have q : 0 ≤ avg lam b K fun φ => lin (fun x => h x - h' x) φ ^ 2 := avg_nonneg' hl _ fun _ => sq_nonneg _
  have e : (fun φ : ι → ℝ => lin (fun x => h x + h' x) φ ^ 2 + lin (fun x => h x - h' x) φ ^ 2) = fun φ => 2 * lin h φ ^ 2 + 2 * lin h' φ ^ 2 := by
    ext φ
    have a1 : lin (fun x => h x + h' x) φ = lin h φ + lin h' φ := by unfold lin; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    have a2 : lin (fun x => h x - h' x) φ = lin h φ - lin h' φ := by unfold lin; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [a1, a2]; ring
  have k := avg_add' (b := b) hl K (t fun x => h x + h' x) (t fun x => h x - h' x)
  rw [e, avg_add' hl K ((Tame.const 2).mul (t h)) ((Tame.const 2).mul (t h')), avg_smul', avg_smul'] at k
  linarith

lemma bxS_sq_mono (hl : ∀ i, 0 < lam i) {K : Matrix ι ι ℝ} (K0 : EntryNonneg K) {h h' : ι → ℝ} (h0 : ∀ x, 0 ≤ h x) (hh : ∀ x, h x ≤ h' x) :
    avg lam b K (fun φ => lin h φ ^ 2) ≤ avg lam b K fun φ => lin h' φ ^ 2 := by
  rw [bxS_sq hl, bxS_sq hl]
  exact sum_le_sum fun x _ => mul_le_mul (hh x) (mf_mono hl K0 (fun _ _ => le_rfl) h0 hh x) (mf_nn hl K0 h0 x) ((h0 x).trans (hh x))
end gen

variable {V : Finset Z4} {l b a t : ℝ}

/-- The couplings of the cube: neighbours, and the lump on the diagonal. -/
lemma bxS_KL : bx_KL a t V = bxS_nK V + Matrix.diagonal fun x : V => t * a ^ 2 * cf a x ^ 2 := by
  ext x y
  rw [Matrix.add_apply, Matrix.diagonal_apply, bx_KL_apply]
  unfold siteK bxS_nK fl
  rw [Matrix.of_apply, NNReal.coe_one]
  by_cases h : nbr (x : Site) y
  · have ne : x ≠ y := fun e => by subst e; exact Spin.nn_ne ((nbr_iff _ _).1 h)
    rw [ite_eq_left h, ite_eq_left ((nbr_iff _ _).1 h), ite_eq_right ne, add_zero]
  · rw [ite_eq_right h, ite_eq_right (mt (nbr_iff _ _).2 h), zero_add]
    refine if_congr ⟨fun e => Subtype.ext e, fun e => congrArg _ e⟩ ?_ rfl
    ring

lemma bxS_KL_nn (t0 : 0 ≤ t) : EntryNonneg (bx_KL a t V) := fun _ _ => bx_siteK_nn t0 _ _
lemma bxS_KL_symm : (bx_KL a t V).IsSymm := by rw [bxS_KL]; exact bxS_nK_symm.add (Matrix.isSymm_diagonal _)

/-- The weights of `X`. -/
noncomputable def bxS_w (a : ℝ) (x : Z4) : ℝ := a ^ 3 * cf a x ^ 3
lemma bxS_w_nn (a0 : 0 < a) (x : Z4) : 0 ≤ bxS_w a x := by have := bx_cf_pos a x; unfold bxS_w; positivity

/-- **Decay with any added mass.** -/
theorem bxS_dec : ∃ C a₀ : ℝ, 0 ≤ C ∧ 0 < a₀ ∧ ∀ (l b a t : ℝ) (V : Finset Z4) (γ : V → ℝ), 0 < l → Critical (phiSpin (l / 4) b) 1 → 0 < a → a ≤ a₀ → 0 ≤ t → (∀ x, 0 ≤ γ x) →
    ∀ x : V, mf (fun _ => l) (fun x => 2 * b + γ x) (bx_KL a t V) (fun x => bxS_w a x) x
      ≤ a * (C * max 1 t ^ 3 * (1 + avg (fun _ => l) (fun x => 2 * b + γ x) (bx_KL a t V) fun φ => lin (fun x : V => bxS_w a x) φ ^ 2) * cf a x) := by
  classical
  obtain ⟨C, C0, hC⟩ := bx_G_ir
  obtain ⟨C', a₀, C0', a00, h⟩ := bx_decay C
  refine ⟨C', a₀, C0', a00, fun l b a t V γ hl hb a0 ha t0 γ0 x => ?_⟩
  have hl' : ∀ _ : V, 0 < l := fun _ => hl
  set S := avg (fun _ : V => l) (fun x => 2 * b + γ x) (bx_KL a t V) fun φ => lin (fun x : V => bxS_w a x) φ ^ 2 with hS
  have S0 : 0 ≤ S := avg_nonneg' hl' _ fun _ => sq_nonneg _
  have cp := bx_cf_pos a
  have w0 : ∀ x : V, 0 ≤ bxS_w a x := fun x => bxS_w_nn a0 x
  set G : V → V → ℝ := S2 (fun _ => l) (fun x => 2 * b + γ x) (bx_KL a 0 V) with hG
  set f : ℝ → V → ℝ := fun t => mf (fun _ => l) (fun x => 2 * b + γ x) (bx_KL a t V) (fun x => bxS_w a x) with hf
  have G1 : ∀ x y : V, G x y ≤ C * bx_gr x y := fun x y => by
    refine le_trans ?_ (hC (a := a) V hl hb x y)
    refine (bxS_S2_anti (b := fun _ : V => 2 * b) hl' (bxS_KL_nn le_rfl) (fun x => by linarith [γ0 x]) x y).trans (le_of_eq ?_)
    unfold bx_G; rw [dite_eq_left ⟨x.2, y.2⟩]
  have G0 : ∀ x y, 0 ≤ G x y := fun x y => S2_nonneg hl' (bxS_KL_nn le_rfl) x y
  have f0 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ f t x := fun t t0 x => mf_nn hl' (bxS_KL_nn t0) w0 x
  have eK : bx_KL a t V = bx_KL a 0 V + Matrix.diagonal fun x : V => t * a ^ 2 * cf a x ^ 2 := by
    rw [bxS_KL (t := t), bxS_KL (t := 0)]
    congr 1
    ext x y; simp [Matrix.add_apply, Matrix.diagonal_apply]
  have stp : ∀ x, f t x ≤ f 0 x + ∑ z, G x z * (t * a ^ 2 * cf a z ^ 2) * f t z := fun x => by
    have w := fun y => walk_SL (lam := fun _ : V => l) (J := bx_KL a 0 V) (v := Matrix.diagonal fun x : V => t * a ^ 2 * cf a x ^ 2) hl' (bxS_KL_nn le_rfl) bxS_KL_symm
      (fun x y => by rw [Matrix.diagonal_apply]; split_ifs <;> positivity) (Matrix.isSymm_diagonal _) (fun x => 2 * b + γ x) x y
    simp only [← eK] at w
    have d : ∀ z y, ∑ z', G x z * (Matrix.diagonal fun x : V => t * a ^ 2 * cf a x ^ 2) z z' * S2 (fun _ => l) (fun x => 2 * b + γ x) (bx_KL a t V) z' y
        = G x z * (t * a ^ 2 * cf a z ^ 2) * S2 (fun _ => l) (fun x => 2 * b + γ x) (bx_KL a t V) z y := fun z y => by
      rw [sum_eq_single z, Matrix.diagonal_apply_eq]
      · intro z' _ ne; rw [Matrix.diagonal_apply_ne _ ne.symm]; ring
      · simp
    simp only [hf]
    unfold mf
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (w y) (w0 y)).trans (le_of_eq ?_)
    simp only [← hG, d, add_mul, sum_add_distrib, sum_mul, mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
  set m : ℝ → Site → ℝ := fun t x => if h : x ∈ V then f t ⟨x, h⟩ / a else 0 with hm
  have m1 : ∀ t (x : V), m t x = f t x / a := fun t x => by simp only [hm]; rw [dite_eq_left x.2]
  have key := h a (max 1 t) S V (m t) (m 0) a0 ha (le_max_left _ _) S0 (fun x => by
      simp only [hm]; split_ifs
      · exact div_nonneg (f0 t t0 _) a0.le
      · exact le_rfl) ?_ ?_ ?_ x x.2
  · rw [m1, div_le_iff₀ a0] at key
    refine key.trans (le_of_eq (by ring))
  · refine le_of_eq ?_
    rw [hS, bxS_sq hl', ← sum_coe_sort V, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [m1]; unfold bxS_w; field_simp; rfl
  · intro x hx
    rw [m1 0 ⟨x, hx⟩]
    simp only [hf]
    unfold mf
    rw [sum_div, ← sum_coe_sort V, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [div_le_iff₀ a0]
    calc _ ≤ C * bx_gr x y * bxS_w a y := mul_le_mul_of_nonneg_right (G1 ⟨x, hx⟩ y) (w0 y)
      _ = _ := by unfold bxS_w; ring
  · intro x hx
    rw [m1 t ⟨x, hx⟩, m1 0 ⟨x, hx⟩]
    have s := stp ⟨x, hx⟩
    rw [div_le_iff₀ a0, add_mul, div_mul_cancel₀ _ a0.ne']
    refine s.trans (add_le_add le_rfl ?_)
    rw [← sum_coe_sort V, mul_sum, sum_mul]
    refine sum_le_sum fun z _ => ?_
    rw [m1]
    calc _ ≤ (C * bx_gr x z) * (max 1 t * a ^ 2 * cf a z ^ 2) * f t z := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (G1 ⟨x, hx⟩ z) ?_ (by positivity) ((G0 _ _).trans (G1 ⟨x, hx⟩ z))) (f0 t t0 z)
          have := le_max_right 1 t
          gcongr
      _ = _ := by field_simp

/-- The part of the weights at distance more than `R` lattice units. -/
noncomputable def bxS_wf (a : ℝ) (R : ℕ) (x : Z4) : ℝ := if R < nrm x then bxS_w a x else 0
/-- The part of the weights near the origin. -/
noncomputable def bxS_wn (a : ℝ) (R : ℕ) (x : Z4) : ℝ := if R < nrm x then 0 else bxS_w a x

lemma bxS_wf_nn (a0 : 0 < a) (R : ℕ) (x : Z4) : 0 ≤ bxS_wf a R x := by unfold bxS_wf; split_ifs; exacts [bxS_w_nn a0 x, le_rfl]
lemma bxS_wn_nn (a0 : 0 < a) (R : ℕ) (x : Z4) : 0 ≤ bxS_wn a R x := by unfold bxS_wn; split_ifs; exacts [le_rfl, bxS_w_nn a0 x]
lemma bxS_wn_le (a0 : 0 < a) (R : ℕ) (x : Z4) : bxS_wn a R x ≤ bxS_w a x := by unfold bxS_wn; split_ifs; exacts [bxS_w_nn a0 x, le_rfl]
lemma bxS_wf_le (a0 : 0 < a) (R : ℕ) (x : Z4) : bxS_wf a R x ≤ bxS_w a x := by unfold bxS_wf; split_ifs; exacts [le_rfl, bxS_w_nn a0 x]
lemma bxS_wnf (a : ℝ) (R : ℕ) (x : Z4) : bxS_wn a R x + bxS_wf a R x = bxS_w a x := by unfold bxS_wn bxS_wf; split_ifs <;> simp

/-- `Ω ≤ 2 / |y|²`. -/
lemma bxS_cf_le (a0 : 0 < a) {R : ℕ} (R0 : 0 < R) {x : Z4} (h : R ≤ nrm x) : cf a x ≤ 2 / (a * R) ^ 2 := by
  have h2 : (a * R) ^ 2 ≤ ∑ i, (a * (x i : ℝ)) ^ 2 := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin 4)) univ_nonempty fun i => (x i).natAbs
    have hi' : nrm x = (x i).natAbs := hi
    refine le_trans ?_ (single_le_sum (f := fun i => (a * (x i : ℝ)) ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
    have h3 : (R : ℝ) ≤ |(x i : ℝ)| := by
      have : (R : ℤ) ≤ |x i| := by rw [Int.abs_eq_natAbs, ← hi']; exact_mod_cast h
      exact_mod_cast this
    rw [mul_pow, mul_pow, ← sq_abs (x i : ℝ)]
    gcongr
  unfold cf conf
  have : (0 : ℝ) < R := by exact_mod_cast R0
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

lemma bxS_cf_two (a : ℝ) (x : Z4) : cf a x ≤ 2 := by
  unfold cf conf
  rw [div_le_iff₀ (by positivity)]
  have : 0 ≤ ∑ i, (a * (x i : ℝ)) ^ 2 := by positivity
  linarith

lemma bxS_w_sum (a0 : 0 < a) (a1 : a ≤ 1) (V : Finset Z4) : ∑ x ∈ V, bxS_w a x ≤ 40000 / a := by
  have h := Current.sum_Om a0 a1 V
  rw [le_div_iff₀ a0, sum_mul]
  refine le_trans (le_of_eq ?_) h
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by unfold bxS_w; rw [cf_Om]; ring

/-- **The far part of `X` in the cube.** -/
theorem bxS_far (hl : 0 < l) (a0 : 0 < a) (a1 : a ≤ 1) (t0 : 0 ≤ t) {β : V → ℝ} {D : ℝ} (D0 : 0 ≤ D) {R : ℕ} (R0 : 0 < R)
    (hD : ∀ x : V, mf (fun _ => l) β (bx_KL a t V) (fun x => bxS_w a x) x ≤ a * (D * cf a x)) :
    avg (fun _ => l) β (bx_KL a t V) (fun φ => lin (fun x : V => bxS_wf a R x) φ ^ 2) ≤ 80000 * D / (a * R) ^ 2 := by
  have hl' : ∀ _ : V, 0 < l := fun _ => hl
  have Rp : (0 : ℝ) < R := by exact_mod_cast R0
  rw [bxS_sq hl']
  have s : ∀ x : V, bxS_wf a R x * mf (fun _ => l) β (bx_KL a t V) (fun x : V => bxS_wf a R x) x ≤ bxS_w a x * (a * (D * (2 / (a * R) ^ 2))) := fun x => by
    have f1 := (mf_mono (b := β) hl' (bxS_KL_nn (a := a) (V := V) t0) (fun _ _ => le_rfl) (fun x : V => bxS_wf_nn a0 R x) (fun x => bxS_wf_le a0 R x) x).trans (hD x)
    have f0 := mf_nn (b := β) hl' (bxS_KL_nn (a := a) (V := V) t0) (fun x : V => bxS_wf_nn a0 R x) x
    by_cases h : R < nrm x.1
    · refine mul_le_mul (bxS_wf_le a0 R x) (f1.trans ?_) f0 (bxS_w_nn a0 x)
      have := bxS_cf_le a0 R0 h.le
      gcongr
    · have : bxS_wf a R x = 0 := ite_eq_right h
      rw [this, zero_mul]
      have := bxS_w_nn a0 x; positivity
  refine (sum_le_sum fun x _ => s x).trans ?_
  rw [← sum_mul, sum_coe_sort V fun x => bxS_w a x]
  refine (mul_le_mul_of_nonneg_right (bxS_w_sum a0 a1 V) (by positivity)).trans (le_of_eq ?_)
  field_simp; ring

/-- **The error of an added mass.** -/
theorem bxS_BBI (hl : 0 < l) (a0 : 0 < a) (t0 : 0 ≤ t) {β B : V → ℝ} (B0 : ∀ x, 0 ≤ B x) {D : ℝ} {R : ℕ}
    (hD : ∀ x : V, mf (fun _ => l) β (bx_KL a t V) (fun x => bxS_w a x) x ≤ a * (D * cf a x)) :
    PhiFour.BB (fun _ => l) β (bx_KL a t V) (Matrix.diagonal B) (fun x : V => bxS_wn a R x) ≤ D ^ 2 * ∑ x, B x * (a * cf a x) ^ 2 := by
  have hl' : ∀ _ : V, 0 < l := fun _ => hl
  unfold PhiFour.BB
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_eq_single x (fun y _ ne => by rw [Matrix.diagonal_apply_ne _ ne.symm, zero_mul]) (by simp), Matrix.diagonal_apply_eq]
  have f1 := (mf_mono (b := β) hl' (bxS_KL_nn (a := a) (V := V) t0) (fun _ _ => le_rfl) (fun x : V => bxS_wn_nn a0 R x) (fun x => bxS_wn_le a0 R x) x).trans (hD x)
  have f0 := mf_nn (b := β) hl' (bxS_KL_nn (a := a) (V := V) t0) (fun x : V => bxS_wn_nn a0 R x) x
  calc _ ≤ B x * ((a * (D * cf a x)) * (a * (D * cf a x))) := mul_le_mul_of_nonneg_left (mul_le_mul f1 f1 f0 (f0.trans f1)) (B0 x)
    _ = _ := by ring
end Rg
