import FixedCoupling.RgFoB
import DSTriviality.PhiBound

/-!
# The model with a lump and an added mass, on a cube

`φ⁴` at each site, coupling `J` between neighbours, site term `½ J a² (t Ω² - w) φ²` in the exponent, where `w ≥ 0` does not decrease when some `|x_i|` increases.
`fo_two_cube`: folding for two sources.  `fo_steps`: the response falls.  `fo_walk`: the first-step inequality against the critical homogeneous lattice.
-/

open MeasureTheory Filter Topology Real
open DSTriviality DSTriviality.Flat DSTriviality.Exit DSTriviality.PhiFour DSTriviality.Spin
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_le le_nrm)
open DSTriviality.GS (nphi nphi_law ev_avg)
open scoped NNReal

set_option linter.unusedSectionVars false

namespace Rg

/-- The added mass does not decrease when one `|x_i|` increases. -/
def fo_Inc {d : ℕ} (w : (Fin d → ℤ) → ℝ) : Prop := ∀ (i : Fin d) x y, |x i| ≤ |y i| → (∀ l, l ≠ i → x l = y l) → w x ≤ w y

/-- The site term: lump minus added mass. -/
noncomputable def fo_f (J a t : ℝ) (w : Z4 → ℝ) (x : Z4) : ℝ := J * a ^ 2 * (t * Om a x ^ 2 - w x)

/-- The two-point function in the cube of radius `N`. -/
noncomputable def fo_G (l mu : ℝ) (J : ℝ≥0) (a t : ℝ) (w : Z4 → ℝ) (N : ℕ) (x y : Z4) : ℝ := gV (nphi l mu) (fo_K J (fo_f J a t w)) (zb N) x y

/-- `m(y) = ⟨χ(y) X⟩ = a² ∑ Ω³ G`, with `χ = φ/a`, `X = a³ ∑ Ω³ φ`. -/
noncomputable def fo_m (l mu : ℝ) (J : ℝ≥0) (a t : ℝ) (w : Z4 → ℝ) (N : ℕ) (y : Z4) : ℝ := a ^ 2 * ∑ x ∈ zb N, Om a x ^ 3 * fo_G l mu J a t w N y x

/-- `S = ⟨X²⟩ = a⁴ ∑ Ω³ m`. -/
noncomputable def fo_S (l mu : ℝ) (J : ℝ≥0) (a t : ℝ) (w : Z4 → ℝ) (N : ℕ) : ℝ := a ^ 4 * ∑ y ∈ zb N, Om a y ^ 3 * fo_m l mu J a t w N y

lemma fo_abs {d : ℕ} {i : Fin d} {k e : ℤ} (he : e = 1 ∨ e = -1) (ek : 0 ≤ e * k) {x : Fin d → ℤ} (h : fo_near i k e x) : |x i| ≤ |refl i k x i| := by
  unfold fo_near at h
  rw [refl_same]
  rcases he with rfl | rfl <;> rcases abs_cases (x i) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (k - x i) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> omega

lemma fo_abs' {d : ℕ} {i : Fin d} {k e : ℤ} (he : e = 1 ∨ e = -1) (ek : 0 ≤ e * k) {x : Fin d → ℤ} (h : ¬ fo_near i k e x) : |refl i k x i| ≤ |x i| := by
  unfold fo_near at h
  rw [refl_same]
  rcases he with rfl | rfl <;> rcases abs_cases (x i) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (k - x i) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> omega

/-- Cubes around the origin contain the images of the far side. -/
lemma fo_cube_far {i : Fin 4} {k e : ℤ} (he : e = 1 ∨ e = -1) (ek : 0 ≤ e * k) {N : ℕ} : ∀ x ∈ zb N, ¬ fo_near i k e x → refl i k x ∈ zb N := fun x hx h => by
  rw [mem_zb, nrm_le] at hx ⊢
  intro l
  by_cases q : l = i
  · subst q
    have a := fo_abs' he ek h
    have b := hx l
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at a
    omega
  · rw [refl_other q]; exact hx l

lemma fo_Om_anti {d : ℕ} {a : ℝ} {i : Fin d} {x y : Fin d → ℤ} (h : |x i| ≤ |y i|) (ho : ∀ l, l ≠ i → x l = y l) : Om a y ≤ Om a x := by
  unfold Om
  have : ∑ l, (x l : ℝ) ^ 2 ≤ ∑ l, (y l : ℝ) ^ 2 := Finset.sum_le_sum fun l _ => by
    by_cases q : l = i
    · subst q; exact sq_le_sq.2 (by exact_mod_cast h)
    · rw [ho l q]
  gcongr

section
variable {l mu : ℝ} {J : ℝ≥0} {a t : ℝ} {w : Z4 → ℝ} (hl : 0 < l) (t0 : 0 ≤ t) (hw : fo_Inc w)

include t0 hw in
lemma fo_f_falls {i : Fin 4} {k e : ℤ} (he : e = 1 ∨ e = -1) (ek : 0 ≤ e * k) (x : Z4) (h : fo_near i k e x) : fo_f J a t w (refl i k x) ≤ fo_f J a t w x := by
  have c := fo_abs he ek h
  have o : ∀ l, l ≠ i → x l = refl i k x l := fun l q => (refl_other q k x).symm
  have h1 := hw i x _ c o
  have h2 := pow_le_pow_left₀ (Om_pos a _).le (fo_Om_anti (a := a) c o) 2
  have J0 : (0 : ℝ) ≤ J := J.2
  unfold fo_f
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

include hl

lemma fo_G_nn (N : ℕ) (x y : Z4) : 0 ≤ fo_G l mu J a t w N x y := fo_gV_nn (nphi_law hl) J.2 _ _ _ _

lemma fo_m_nn (N : ℕ) (y : Z4) : 0 ≤ fo_m l mu J a t w N y :=
  mul_nonneg (sq_nonneg a) (Finset.sum_nonneg fun x _ => mul_nonneg (pow_pos (Om_pos a x) 3).le (fo_G_nn hl N _ _))

omit hl in
lemma fo_m_out {N : ℕ} {y : Z4} (h : y ∉ zb N) : fo_m l mu J a t w N y = 0 := by
  unfold fo_m
  rw [Finset.sum_eq_zero fun x _ => ?_, mul_zero]
  unfold fo_G gV
  rw [dite_eq_right fun q => h q.1, mul_zero]

include t0 hw

/-- **Folding for two sources in a cube**, along the plane `x_i = k/2`, onto the side of the origin (`e k ≥ 0`), for all `u`, `v`. -/
theorem fo_two_cube {i : Fin 4} {k e : ℤ} (he : e = 1 ∨ e = -1) (ek : 0 ≤ e * k) (N : ℕ) (u v : Z4) :
    fo_G l mu J a t w N u v ≤ fo_G l mu J a t w N (fo_fold i k e u) (fo_fold i k e v) :=
  fo_gV_two (fo_cube_far he ek) (nphi_law hl) J.2 he (fo_f_falls t0 hw he ek) u v

/-- The response does not increase if one `|x_i|` increases. -/
lemma fo_step (N : ℕ) {i : Fin 4} {x y : Z4} (h : |x i| < |y i|) (ho : ∀ l, l ≠ i → x l = y l) : fo_m l mu J a t w N y ≤ fo_m l mu J a t w N x := by
  obtain ⟨e, he, ey⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e * y i = |y i| := by
    rcases abs_cases (y i) with ⟨q, _⟩ | ⟨q, _⟩
    · exact ⟨1, Or.inl rfl, by rw [q, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [q]; ring⟩
  have ex : e * x i ≤ |x i| ∧ -|x i| ≤ e * x i := by
    rcases he with rfl | rfl <;> rcases abs_cases (x i) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q] <;> constructor <;> omega
  set k := x i + y i with hk
  have ek : 0 ≤ e * k := by rw [hk, mul_add]; omega
  have far : ¬ fo_near i k e y := by unfold fo_near; rw [hk]; rcases he with rfl | rfl <;> omega
  have fy : fo_fold i k e y = x := by
    unfold fo_fold; rw [ite_eq_right far]
    ext m
    by_cases q : m = i
    · subst q; rw [refl_same, hk]; ring
    · rw [refl_other q, ho m q]
  have := fo_gV_resp (i := i) (V := zb N) (fo_cube_far he ek) (nphi_law (mu := mu) hl) J.2 he (fo_f_falls (J := J) (a := a) t0 hw he ek)
    (w := fun x => Om a x ^ 3) (fun x => (pow_pos (Om_pos a x) 3).le) (fun x h => pow_le_pow_left₀ (Om_pos a _).le
      (fo_Om_anti (fo_abs he ek h) fun l q => (refl_other q k x).symm) 3) y
  rw [fy] at this
  exact mul_le_mul_of_nonneg_left this (sq_nonneg a)

/-- **The response falls**: every coordinate may be replaced by one of smaller size. -/
theorem fo_steps (N : ℕ) {x y : Z4} (h : ∀ i, x i = y i ∨ |x i| < |y i|) : fo_m l mu J a t w N y ≤ fo_m l mu J a t w N x := by
  classical
  have key : ∀ s : Finset (Fin 4), fo_m l mu J a t w N y ≤ fo_m l mu J a t w N fun j => if j ∈ s then x j else y j := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine ih.trans ?_
      rcases h i with e | e
      · refine le_of_eq (congrArg _ (funext fun j => ?_))
        by_cases q : j = i
        · subst q; simp [hi, e]
        · simp [Finset.mem_insert, q]
      · exact fo_step hl t0 hw N (i := i) (by simpa [hi] using e) fun j q => by simp [Finset.mem_insert, q]
  simpa using key Finset.univ

end

section
variable {l mu : ℝ} (hl : 0 < l)
include hl

lemma fo_gV_S2 (K : Z4 → Z4 → ℝ) {V : Finset Z4} {c d : Z4} (hc : c ∈ V) (hd : d ∈ V) :
    gV (nphi l mu) K V c d = S2 (fun _ => 4 * l) (fun _ => mu) (Matrix.of fun a b : V => K a b) ⟨c, hc⟩ ⟨d, hd⟩ := by
  unfold gV; rw [dite_eq_left ⟨hc, hd⟩]; exact ev_avg hl _ _

omit hl in
lemma fo_S2_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (lam b w : ι → ℝ) (M : Matrix ι ι ℝ) (x y : ι) :
    S2 lam b (M + Matrix.diagonal w) x y = S2 lam (fun i => b i - w i) M x y := by unfold S2 avg; rw [weight_diagonal]

omit hl in
lemma fo_diag_nn {V : Finset Z4} {g : Z4 → ℝ} (hg : ∀ x, 0 ≤ g x) : EntryNonneg (Matrix.diagonal fun a : V => g a) := fun a b => by
  by_cases q : a = b
  · subst q; rw [Matrix.diagonal_apply_eq]; exact hg _
  · rw [Matrix.diagonal_apply_ne _ q]

/-- The added mass can be put into the single-site law. -/
lemma fo_shift {J : ℝ≥0} (f f' : Z4 → ℝ) {V : Finset Z4} {c d : Z4} (hc : c ∈ V) (hd : d ∈ V) :
    gV (nphi l mu) (fo_K J fun x => f x - f' x) V c d
      = S2 (fun _ => 4 * l) (fun a : V => mu + f' a) ((Matrix.of fun a b : V => fl J a b) + Matrix.diagonal fun a : V => f a) ⟨c, hc⟩ ⟨d, hd⟩ := by
  have q : (Matrix.of fun a b : V => fo_K J (fun x => f x - f' x) a b)
      = ((Matrix.of fun a b : V => fl J a b) + Matrix.diagonal fun a : V => f a) + Matrix.diagonal fun a : V => -f' a := by
    ext a b
    simp only [Matrix.add_apply, Matrix.of_apply, fo_K, fl]
    by_cases r : a = b
    · subst r; simp only [Matrix.diagonal_apply_eq, ite_true]; ring
    · rw [Matrix.diagonal_apply_ne _ r, Matrix.diagonal_apply_ne _ r, ite_eq_right fun g => r (Subtype.ext g)]; ring
  rw [fo_gV_S2 hl _ hc hd, q, fo_S2_diag]
  congr 1; ext a; ring

/-- Without the lump, with the added mass: at most the critical homogeneous lattice. -/
lemma fo_base {J : ℝ≥0} {f' : Z4 → ℝ} (f0' : ∀ x, 0 ≤ f' x) {V : Finset Z4} {c d : Z4} (hc : c ∈ V) (hd : d ∈ V) :
    J * S2 (fun _ => 4 * l) (fun a : V => mu + f' a) (Matrix.of fun a b : V => fl J a b) ⟨c, hc⟩ ⟨d, hd⟩ ≤ g0 l mu J (c - d) := by
  refine le_trans ?_ (gg_le hl V c d)
  unfold gg
  have Ms : (Matrix.of fun a b : V => fl J a b).IsSymm := by ext a b; change fl J b a = fl J a b; unfold fl; rw [Spin.nn_symm]
  have M0 : EntryNonneg (Matrix.of fun a b : V => fl J a b) := fun a b => fl_nonneg _ _
  have k := S2_le_add (lam := fun _ : V => 4 * l) (fun _ => by positivity) M0 Ms (fo_diag_nn f0') (Matrix.isSymm_diagonal _) (fun a : V => mu + f' a) ⟨c, hc⟩ ⟨d, hd⟩
  refine mul_le_mul_of_nonneg_left (k.trans (le_of_eq ?_)) J.2
  rw [fo_gV_S2 hl _ hc hd, fo_S2_diag]
  congr 1; ext a; ring

/-- **The first-step inequality**, for the site term `f - f'` with `f, f' ≥ 0`. -/
theorem fo_walk {J : ℝ≥0} {f f' : Z4 → ℝ} (f0 : ∀ x, 0 ≤ f x) (f0' : ∀ x, 0 ≤ f' x) (V : Finset Z4) (x y : Z4) :
    J * gV (nphi l mu) (fo_K J fun x => f x - f' x) V x y
      ≤ g0 l mu J (x - y) + ∑ z ∈ V, g0 l mu J (x - z) * (f z * gV (nphi l mu) (fo_K J fun x => f x - f' x) V z y) := by
  have J0 : (0 : ℝ) ≤ J := J.2
  have gn : ∀ v, 0 ≤ g0 l mu J v := fun v => mul_nonneg J0 ENNReal.toReal_nonneg
  by_cases h : x ∈ V ∧ y ∈ V
  swap
  · have : gV (nphi l mu) (fo_K J fun x => f x - f' x) V x y = 0 := by rw [gV, dite_eq_right h]
    rw [this, mul_zero]
    exact add_nonneg (gn _) (Finset.sum_nonneg fun z _ => mul_nonneg (gn _) (mul_nonneg (f0 z) (fo_gV_nn (nphi_law hl) J0 _ _ _ _)))
  obtain ⟨hx, hy⟩ := h
  have hl4 : ∀ _ : V, 0 < 4 * l := fun _ => by positivity
  have M0 : EntryNonneg (Matrix.of fun a b : V => fl J a b) := fun a b => fl_nonneg _ _
  have Ms : (Matrix.of fun a b : V => fl J a b).IsSymm := by ext a b; change fl J b a = fl J a b; unfold fl; rw [Spin.nn_symm]
  have W := walk_SL hl4 M0 Ms (fo_diag_nn f0) (Matrix.isSymm_diagonal _) (fun a : V => mu + f' a) ⟨x, hx⟩ ⟨y, hy⟩
  rw [fo_shift hl f f' hx hy, ← Finset.sum_coe_sort V fun z => g0 l mu J (x - z) * (f z * gV (nphi l mu) (fo_K J fun x => f x - f' x) V z y)]
  refine (mul_le_mul_of_nonneg_left W J0).trans ?_
  rw [mul_add]
  refine add_le_add (fo_base hl f0' hx hy) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Finset.sum_eq_single z (fun z' _ q => by rw [Matrix.diagonal_apply_ne _ q.symm, mul_zero, zero_mul]) (by simp), Matrix.diagonal_apply_eq,
    fo_shift hl f f' z.2 hy]
  have q := fo_base (mu := mu) (J := J) hl f0' hx z.2
  have r := mul_nonneg (f0 z) (S2_nonneg (b := fun a : V => mu + f' a) hl4 (fun i j => add_nonneg (M0 i j) (fo_diag_nn f0 i j)) z ⟨y, hy⟩)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right q r)
  simp only [mul_assoc]

end

end Rg
