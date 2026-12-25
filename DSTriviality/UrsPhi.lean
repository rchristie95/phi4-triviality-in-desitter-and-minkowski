module

public import DSTriviality.UrsLaw
public import DSTriviality.Cjn

/-!
# Signed sources and imaginary sources for `φ⁴` spins

`cmp_phi`: the inequalities `Cmp` for `φ⁴` spins, as limits of blocks of Ising spins.  `cmp_avg`: the same for couplings, masses and quartic terms that depend on the site; larger masses play the role of smaller couplings.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace DSTriviality.Urs

open Src (lin)
open Spin (ising ev Tm)
open GS PhiFour
open scoped NNReal

/-! ### Linear images -/

section map
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The image of the field. -/
def im (m : ι → κ → ℝ) (φ : κ → ℝ) : ι → ℝ := fun x => ∑ p, m x p * φ p

/-- The source for the image. -/
def pb (m : ι → κ → ℝ) (y : ι → ℝ) : κ → ℝ := fun p => ∑ x, y x * m x p

lemma lin_im (m : ι → κ → ℝ) (y : ι → ℝ) (φ : κ → ℝ) : lin y (im m φ) = lin (pb m y) φ := by
  unfold Src.lin im pb
  simp only [mul_sum, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun x _ => by ring

variable {m : ι → κ → ℝ} (m0 : ∀ x p, 0 ≤ m x p)
include m0

lemma pb_nn {y : ι → ℝ} (y0 : ∀ x, 0 ≤ y x) (p : κ) : 0 ≤ pb m y p := sum_nonneg fun x _ => mul_nonneg (y0 x) (m0 x p)

lemma pb_abs {y h : ι → ℝ} (hh : ∀ x, |h x| ≤ y x) (p : κ) : |pb m h p| ≤ pb m y p := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (m0 x p)]; exact mul_le_mul_of_nonneg_right (hh x) (m0 x p)

/-- **The inequalities pass to linear images.** -/
lemma Cmp.map {a b : ((κ → ℝ) → ℝ) → ℝ} {y h : ι → ℝ} (C : Cmp a b (pb m y) (pb m h)) : Cmp (fun f => a fun φ => f (im m φ)) (fun f => b fun φ => f (im m φ)) y h := by
  refine ⟨?_, ?_, ?_, fun k k0 => ?_, fun k k0 => ?_, fun k k' k0 k0' => ?_, fun y1 y10 y11 c1 k k' k0 k0' => ?_⟩ <;> simp only [lin_im]
  · exact C.pos
  · exact C.r1
  · exact C.r2
  · exact C.mean _ (pb_nn m0 k0)
  · exact C.diff _ (pb_nn m0 k0)
  · exact C.two _ _ (pb_nn m0 k0) (pb_nn m0 k0')
  · simp only [lin_im] at c1
    exact C.chi _ (pb_nn m0 y10) (fun p => sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (y11 x) (m0 x p)) c1 _ _ (pb_nn m0 k0) (pb_nn m0 k0')

omit m0 in
lemma Pos.map {b : ((κ → ℝ) → ℝ) → ℝ} {y : ι → ℝ} (P : Pos (fun f => b fun φ => f (im m φ)) y) : Pos b (pb m y) := fun t t0 t1 => by
  have := P t t0 t1
  simpa only [lin_im] using this

end map

/-- Equal averages of measurable functions. -/
lemma Cmp.congr {ι : Type} [Fintype ι] [DecidableEq ι] {a b a' b' : ((ι → ℝ) → ℝ) → ℝ} {y h : ι → ℝ} (C : Cmp a b y h) (ea : ∀ f, Measurable f → a' f = a f) (eb : ∀ f, Measurable f → b' f = b f) : Cmp a' b' y h := by
  have m := fun k : ι → ℝ => lin_m k
  have c := (m y).cos; have s := (m y).sin; have e := (m h).exp
  have me : ∀ k, Measurable fun φ => lin k φ * Real.exp (lin h φ) := fun k => (m k).mul e
  have ms : ∀ k, Measurable fun φ => lin k φ * Real.sin (lin y φ) := fun k => (m k).mul s
  have mm : ∀ k k', Measurable fun φ => lin k φ * lin k' φ := fun k k' => (m k).mul (m k')
  have mc : ∀ k k', Measurable fun φ => lin k φ * lin k' φ * Real.cos (lin y φ) := fun k k' => (mm k k').mul c
  refine ⟨?_, ?_, ?_, fun k k0 => ?_, fun k k0 => ?_, fun k k' k0 k0' => ?_, fun y1 y10 y11 c1 k k' k0 k0' => ?_⟩
  · rw [ea _ c]; exact C.pos
  · rw [ea _ c, eb _ c, ea _ e, eb _ e]; exact C.r1
  · rw [ea _ c, eb _ c, ea _ e, eb _ e]; exact C.r2
  · rw [eb _ c, eb _ e, eb _ (me k), eb _ (ms k)]; exact C.mean k k0
  · rw [ea _ c, eb _ c, ea _ e, eb _ e, eb _ (me k), eb _ (ms k), ea _ (me k), ea _ (ms k)]; exact C.diff k k0
  · rw [eb _ c, eb _ (ms k), eb _ (ms k'), eb _ (mm k k'), eb _ (mc k k')]; exact C.two k k' k0 k0'
  · have c' := (m y1).cos
    have s' : ∀ k, Measurable fun φ => lin k φ * Real.sin (lin y1 φ) := fun k => (m k).mul (m y1).sin
    have q' : Measurable fun φ => lin k φ * lin k' φ * Real.cos (lin y1 φ) := (mm k k').mul c'
    rw [eb _ c'] at c1
    rw [eb _ c, eb _ (ms k), eb _ (ms k'), eb _ (mc k k'), eb _ c', eb _ (s' k), eb _ (s' k'), eb _ q']
    exact C.chi y1 y10 y11 c1 k k' k0 k0'

/-! ### Limits -/

section lim
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The functions for which averages converge. -/
def Gd (f : (ι → ℝ) → ℝ) : Prop := Continuous f ∧ Tm nsq f

lemma Gd.mul {f g : (ι → ℝ) → ℝ} (hf : Gd f) (hg : Gd g) : Gd fun φ => f φ * g φ := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

lemma gd_lin (k : ι → ℝ) : Gd (lin k) := ⟨Src.lin_cont k, by
  have := Tm.sum (N := nsq (ι := ι)) PhiFour.nsq_nonneg univ (f := fun x φ => k x * φ x) fun x => (Tm.const _).mul (Spin.tm_coord x)
  exact this⟩

lemma gd_bd {f : (ι → ℝ) → ℝ} (hf : Continuous f) (h : ∀ φ, |f φ| ≤ 1) : Gd f := ⟨hf, hf.measurable, 1, 0, zero_le_one, le_rfl, fun φ => by simpa using h φ⟩

lemma gd_cos (y : ι → ℝ) (t : ℝ) : Gd fun φ => Real.cos (t * lin y φ) := gd_bd (by fun_prop) fun _ => Real.abs_cos_le_one _
lemma gd_cos1 (y : ι → ℝ) : Gd fun φ => Real.cos (lin y φ) := gd_bd (by fun_prop) fun _ => Real.abs_cos_le_one _
lemma gd_sin (y : ι → ℝ) : Gd fun φ => Real.sin (lin y φ) := gd_bd (by fun_prop) fun _ => Real.abs_sin_le_one _

lemma lin_nsq (h φ : ι → ℝ) : |lin h φ| ≤ nsq h + nsq φ := by
  unfold Src.lin PhiFour.nsq
  rw [← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]; nlinarith [sq_abs (h x), sq_abs (φ x), sq_nonneg (|h x| - |φ x|), sq_nonneg (h x), sq_nonneg (φ x)]

lemma gd_exp (h : ι → ℝ) : Gd fun φ => Real.exp (lin h φ) := ⟨by fun_prop, by fun_prop, Real.exp (nsq h), 1, (Real.exp_pos _).le, zero_le_one, fun φ => by
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, one_mul]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (lin_nsq h φ))⟩

lemma gd_abs (y : ι → ℝ) : Gd fun φ => |lin y φ| := ⟨by fun_prop, by fun_prop, Real.exp (nsq y), 1, (Real.exp_pos _).le, zero_le_one, fun φ => by
  rw [abs_abs, ← Real.exp_add, one_mul]; exact (lin_nsq y φ).trans ((by linarith : nsq y + nsq φ ≤ nsq y + nsq φ + 1).trans (Real.add_one_le_exp _))⟩

/-- **The inequalities pass to limits.** -/
lemma Cmp.lim {a b : ℕ → ((ι → ℝ) → ℝ) → ℝ} {a' b' : ((ι → ℝ) → ℝ) → ℝ} {y h : ι → ℝ} (ha : ∀ f, Gd f → Tendsto (fun n => a n f) atTop (𝓝 (a' f))) (hb : ∀ f, Gd f → Tendsto (fun n => b n f) atTop (𝓝 (b' f)))
    (C : ∀ᶠ n in atTop, Cmp (a n) (b n) y h) (p1 : 0 < a' fun φ => Real.cos (lin y φ)) (p2 : 0 < b' fun φ => Real.cos (lin y φ)) (p3 : 0 < a' fun φ => Real.exp (lin h φ)) (p4 : 0 < b' fun φ => Real.exp (lin h φ)) :
    Cmp a' b' y h := by
  have c := gd_cos1 y; have s := gd_sin y; have e := gd_exp h
  refine ⟨p1, ?_, ?_, fun k k0 => ?_, fun k k0 => ?_, fun k k' k0 k0' => ?_, fun y1 y10 y11 c1 k k' k0 k0' => ?_⟩
  · exact le_of_tendsto_of_tendsto ((ha _ e).mul (hb _ c)) ((ha _ c).mul (hb _ e)) (C.mono fun n C => C.r1)
  · exact le_of_tendsto_of_tendsto ((hb _ e).mul (hb _ c)) ((ha _ c).mul (ha _ e)) (C.mono fun n C => C.r2)
  · exact le_of_tendsto_of_tendsto ((hb _ ((gd_lin k).mul e)).abs.mul (hb _ c)) ((hb _ ((gd_lin k).mul s)).mul (hb _ e)) (C.mono fun n C => C.mean k k0)
  · exact le_of_tendsto_of_tendsto (((hb _ ((gd_lin k).mul e)).div (hb _ e) p4.ne').sub ((ha _ ((gd_lin k).mul e)).div (ha _ e) p3.ne')).abs
      (((hb _ ((gd_lin k).mul s)).div (hb _ c) p2.ne').sub ((ha _ ((gd_lin k).mul s)).div (ha _ c) p1.ne')) (C.mono fun n C => C.diff k k0)
  · exact le_of_tendsto_of_tendsto (hb _ ((gd_lin k).mul (gd_lin k'))) (((hb _ (((gd_lin k).mul (gd_lin k')).mul c)).div (hb _ c) p2.ne').add
      (((hb _ ((gd_lin k).mul s)).div (hb _ c) p2.ne').mul ((hb _ ((gd_lin k').mul s)).div (hb _ c) p2.ne'))) (C.mono fun n C => C.two k k' k0 k0')
  · have X : ∀ Y : ι → ℝ, (b' fun φ => Real.cos (lin Y φ)) ≠ 0 → Tendsto (fun n => b n (fun φ => lin k φ * lin k' φ * Real.cos (lin Y φ)) / b n (fun φ => Real.cos (lin Y φ)) + b n (fun φ => lin k φ * Real.sin (lin Y φ)) / b n (fun φ => Real.cos (lin Y φ)) * (b n (fun φ => lin k' φ * Real.sin (lin Y φ)) / b n fun φ => Real.cos (lin Y φ)))
        atTop (𝓝 _) := fun Y h0 => (((hb _ (((gd_lin k).mul (gd_lin k')).mul (gd_cos1 Y))).div (hb _ (gd_cos1 Y)) h0).add
      (((hb _ ((gd_lin k).mul (gd_sin Y))).div (hb _ (gd_cos1 Y)) h0).mul ((hb _ ((gd_lin k').mul (gd_sin Y))).div (hb _ (gd_cos1 Y)) h0)))
    refine le_of_tendsto_of_tendsto (X y1 c1.ne') (X y p2.ne') ?_
    filter_upwards [C, (hb _ (gd_cos1 y1)).eventually_const_lt c1] with n C h1
    exact C.chi y1 y10 y11 h1 k k' k0 k0'

/-- Positivity on a segment holds from some place on, for equi-Lipschitz functions. -/
lemma pos_ev {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {K : ℝ} (hf : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) (L : ∀ᶠ n in atTop, ∀ s t, |f n s - f n t| ≤ K * |s - t|) (hg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < g t) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < f n t := by
  refine isCompact_Icc.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ t ∈ s, 0 < f n t) (by simp) (fun s t st h => h.mono fun n h x hx => h x (st hx))
    (fun s t h1 h2 => by filter_upwards [h1, h2] with n h1 h2 x hx; exact hx.elim (h1 x) (h2 x)) fun t ht => ?_
  have p := hg t ht.1 ht.2
  have d0 : 0 < g t / (2 * (|K| + 1)) := by positivity
  refine ⟨Metric.ball t (g t / (2 * (|K| + 1))), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t d0), ?_⟩
  filter_upwards [L, (hf t).eventually_const_lt (show g t / 2 < g t by linarith)] with n h1 h2 s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have a := (abs_le.1 (h1 s t)).1
  have b : K * |s - t| ≤ g t / 2 := by
    calc K * |s - t| ≤ (|K| + 1) * (g t / (2 * (|K| + 1))) := by
          refine mul_le_mul ((le_abs_self K).trans (by linarith)) hs.le (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  linarith

end lim

/-! ### Blocks of Ising spins -/

variable {V : Type} [Fintype V] [DecidableEq V]

lemma sum_lip {α : Type*} (S : Finset α) {w c : α → ℝ} (w0 : ∀ r, 0 ≤ w r) (s t : ℝ) : |∑ r ∈ S, Real.cos (s * c r) * w r - ∑ r ∈ S, Real.cos (t * c r) * w r| ≤ (∑ r ∈ S, |c r| * w r) * |s - t| := by
  have k : ∀ r ∈ S, |Real.cos (s * c r) * w r - Real.cos (t * c r) * w r| ≤ |c r| * w r * |s - t| := fun r _ => by
    have h := Real.abs_cos_sub_cos_le (s * c r) (t * c r)
    have e1 : |s * c r - t * c r| = |s - t| * |c r| := by rw [← sub_mul, abs_mul]
    have e2 : |Real.cos (s * c r) * w r - Real.cos (t * c r) * w r| = |Real.cos (s * c r) - Real.cos (t * c r)| * w r := by rw [← sub_mul, abs_mul, abs_of_nonneg (w0 r)]
    rw [e2]
    have := mul_le_mul_of_nonneg_right (h.trans e1.le) (w0 r)
    linarith
  rw [← sum_sub_distrib, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum k)

lemma ising_lip (A : Matrix V V ℝ) (y : V → ℝ) (s t : ℝ) : |ev (ising 1) A (fun φ => Real.cos (s * lin y φ)) - ev (ising 1) A fun φ => Real.cos (t * lin y φ)| ≤ (ev (ising 1) A fun φ => |lin y φ|) * |s - t| := by
  rw [ev_sm A (g := fun φ => Real.cos (s * lin y φ)) (((lin_m y).const_mul s).cos), ev_sm A (g := fun φ => Real.cos (t * lin y φ)) (((lin_m y).const_mul t).cos), ev_sm A (g := fun φ => |lin y φ|) ((lin_m y).abs),
    ← sub_div, abs_div, abs_of_pos (zz0_pos A), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (sum_lip univ (fun r => (Real.exp_pos _).le) s t) (zz0_pos A).le

lemma exp_z {ρ : Measure ℝ} (hρ : Spin.Law ρ) (A : Matrix V V ℝ) {f : (V → ℝ) → ℝ} (hf : Tm nsq f) (h : ∀ φ, 0 < f φ) : 0 < ev ρ A f := by
  have := hρ.fin
  have : NeZero ρ := ⟨hρ.ne⟩
  have ne : NeZero (Spin.free V ρ) := ⟨by
    rw [Ne, ← Measure.measure_univ_eq_zero, Measure.pi_univ, Finset.prod_eq_zero_iff]
    rintro ⟨_, _, h⟩
    exact hρ.ne (Measure.measure_univ_eq_zero.1 h)⟩
  refine div_pos ?_ (Spin.Z_pos hρ A)
  rw [integral_pos_iff_support_of_nonneg (fun φ => (mul_pos (h φ) (Real.exp_pos _)).le) (Spin.ev_int hρ A hf)]
  have : Function.support (fun φ => f φ * Real.exp (pair A φ)) = Set.univ := Set.eq_univ_of_forall fun φ => (mul_pos (h φ) (Real.exp_pos _)).ne'
  rw [this, pos_iff_ne_zero]
  exact fun h => ne.out (Measure.measure_univ_eq_zero.1 h)

/-- **`φ⁴` spins.** -/
theorem cmp_phi {l mu : ℝ} (hl : 0 < l) {A B : Matrix V V ℝ} (h0 : ∀ x y, 0 ≤ A x y) (hAB : ∀ x y, A x y ≤ B x y) (sA : ∀ x y, A x y = A y x) (sB : ∀ x y, B x y = B y x) {y h : V → ℝ} (y0 : ∀ x, 0 ≤ y x)
    (hh : ∀ x, |h x| ≤ y x) (P : Pos (ev (nphi l mu) B) y) : Cmp (ev (nphi l mu) A) (ev (nphi l mu) B) y h := by
  have hB := fun x y => (h0 x y).trans (hAB x y)
  have L := nphi_law (mu := mu) hl
  have lim : ∀ (C : Matrix V V ℝ) (f : (V → ℝ) → ℝ), Gd f → Tendsto (fun b => ev (bl l mu b) C f) atTop (𝓝 (ev (nphi l mu) C f)) := fun C f hf => ev_lim hl C hf.1 hf.2
  obtain ⟨An, hA⟩ : ∃ An : V → V → ℝ≥0, ∀ x y, (An x y : ℝ) = A x y := ⟨fun x y => ⟨A x y, h0 x y⟩, fun _ _ => rfl⟩
  obtain ⟨Bn, hBn⟩ : ∃ Bn : V → V → ℝ≥0, ∀ x y, (Bn x y : ℝ) = B x y := ⟨fun x y => ⟨B x y, hB x y⟩, fun _ _ => rfl⟩
  have AB : ∀ x y, An x y ≤ Bn x y := fun x y => by rw [← NNReal.coe_le_coe, hA, hBn]; exact hAB x y
  have sAn : ∀ x y, An x y = An y x := fun x y => NNReal.eq (by rw [hA, hA, sA])
  have sBn : ∀ x y, Bn x y = Bn y x := fun x y => NNReal.eq (by rw [hBn, hBn, sB])
  -- the blocks as Ising systems
  have rep : ∀ᶠ b : ℕ in atTop, ∃ (m : V → V × Fin b → ℝ) (KA KB' : Matrix (V × Fin b) (V × Fin b) ℝ), (∀ x p, 0 ≤ m x p) ∧ (∀ p q, 0 ≤ KA p q) ∧ (∀ p q, KA p q ≤ KB' p q) ∧
      (∀ f, Measurable f → ev (bl l mu b) A f = ev (ising 1) KA fun φ => f (im m φ)) ∧ ∀ f, Measurable f → ev (bl l mu b) B f = ev (ising 1) KB' fun φ => f (im m φ) := by
    filter_upwards [den_pos (mu * al l ^ 2)] with b hb
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = GS.th (mu * al l ^ 2) b := ⟨⟨_, one_div_nonneg.2 hb.2.le⟩, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, (Q : ℝ) = al l / be b ^ 3 := ⟨⟨_, div_nonneg (al_pos hl).le (pow_pos hb.1 _).le⟩, rfl⟩
    have E : ∀ (C : Matrix V V ℝ) (Cn : V → V → ℝ≥0) (_ : ∀ x y, (Cn x y : ℝ) = C x y) (sC : ∀ x y, Cn x y = Cn y x) (f : (V → ℝ) → ℝ), Measurable f →
        ev (bl l mu b) C f = ev (ising 1) (KM (KB θ Q Cn sC b)) fun φ => f (im (fun (x : V) (p : V × Fin b) => if p.1 = x then (Q : ℝ) else 0) φ) := fun C Cn c0 sC f hf => by
      have := ev_block (θ := θ) (Q := Q) (J := Cn) (sJ := sC) (b := b) hf
      rw [hθ, show (fun x y => (Cn x y : ℝ)) = C from funext fun x => funext fun y => c0 x y] at this
      have q : blk (GS.th (mu * al l ^ 2) b) Q b = bl l mu b := by unfold bl; rw [hQ]
      rw [q] at this
      rw [← this]
      congr 1; ext φ; congr 1; ext x
      unfold im
      rw [Fintype.sum_prod_type, sum_eq_single x (fun z _ hz => sum_eq_zero fun i _ => by simp [hz]) fun h => absurd (mem_univ x) h, mul_sum]
      simp
    refine ⟨_, _, _, fun x p => ?_, KM_nonneg _, fun p q => ?_, E A An hA sAn, E B Bn hBn sBn⟩
    · split_ifs <;> [exact Q.coe_nonneg; exact le_rfl]
    · unfold KM
      rw [NNReal.coe_le_coe, KB_mk, KB_mk]
      split_ifs
      · exact le_rfl
      · gcongr; exact AB _ _
      · gcongr; exact AB _ _
  -- positivity for the blocks
  have posb : ∀ᶠ b : ℕ in atTop, Pos (ev (bl l mu b) B) y := by
    have K := (lim B _ (gd_abs y)).eventually_le_const (lt_add_one _)
    refine (pos_ev (K := (ev (nphi l mu) B fun φ => |lin y φ|) + 1) (f := fun b t => ev (bl l mu b) B fun φ => Real.cos (t * lin y φ)) (g := fun t => ev (nphi l mu) B fun φ => Real.cos (t * lin y φ)) (fun t => lim B _ (gd_cos y t)) ?_ P).mono fun b hb t t0 t1 => hb t ⟨t0, t1⟩
    filter_upwards [rep, K] with b hb hK s t
    obtain ⟨m, KA, KB', -, -, -, -, e⟩ := hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (abs_nonneg _))
    rw [e _ (gd_cos y s).1.measurable, e _ (gd_cos y t).1.measurable, e _ (gd_abs y).1.measurable]
    simp only [lin_im]
    exact ising_lip KB' (pb m y) s t
  have C : ∀ h' : V → ℝ, (∀ x, |h' x| ≤ y x) → ∀ᶠ b : ℕ in atTop, Cmp (ev (bl l mu b) A) (ev (bl l mu b) B) y h' := fun h' hh' => by
    filter_upwards [rep, posb] with b hb hP
    obtain ⟨m, KA, KB', m0, k0, k1, e1, e2⟩ := hb
    have P' : Pos (ev (ising 1) KB') (pb m y) := Pos.map fun t t0 t1 => by have := hP t t0 t1; rw [e2 _ (gd_cos y t).1.measurable] at this; exact this
    exact (Cmp.map m0 (cmp_ising k0 k1 (pb_nn m0 y0) (pb_abs m0 hh') P')).congr e1 e2
  have ex : ∀ (D : Matrix V V ℝ) (h' : V → ℝ), 0 < ev (nphi l mu) D fun φ => Real.exp (lin h' φ) := fun D h' => exp_z L D (gd_exp h').2 fun _ => Real.exp_pos _
  have pB : 0 < ev (nphi l mu) B fun φ => Real.cos (lin y φ) := by have := P 1 zero_le_one le_rfl; simpa only [one_mul] using this
  have pA : 0 < ev (nphi l mu) A fun φ => Real.cos (lin y φ) := by
    have c := gd_cos1 y; have e := gd_exp (0 : V → ℝ)
    have := le_of_tendsto_of_tendsto ((lim A _ e).mul (lim B _ c)) ((lim A _ c).mul (lim B _ e)) ((C 0 fun x => by simpa using y0 x).mono fun n C => C.r1)
    exact pos_of_mul_pos_left ((mul_pos (ex A 0) pB).trans_le this) (ex B 0).le
  exact Cmp.lim (lim A) (lim B) (C h hh) pA pB (ex A h) (ex B h)

/-! ### Couplings and masses that depend on the site -/

/-- **General finite `φ⁴` systems.** -/
theorem cmp_avg {lam : V → ℝ} (hl : ∀ x, 0 < lam x) (b : V → ℝ) {K : Matrix V V ℝ} (hK : EntryNonneg K) (sK : K.IsSymm) {t : V → ℝ} (t0 : ∀ x, 0 ≤ t x) {y h : V → ℝ} (y0 : ∀ x, 0 ≤ y x) (hh : ∀ x, |h x| ≤ y x)
    (P : Pos (avg lam b K) y) : Cmp (avg lam (fun x => b x + t x) K) (avg lam b K) y h := by
  have r : ∀ x, 0 < √√(lam x) := fun x => Real.sqrt_pos.2 (Real.sqrt_pos.2 (hl x))
  set c : V → ℝ := fun x => 1 / √√(lam x) with hc
  have c0 : ∀ x, 0 < c x := fun x => one_div_pos.2 (r x)
  have r4 : ∀ x, √√(lam x) ^ 4 = lam x := fun x => by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hl x).le]
  have c4 : (fun x => lam x * c x ^ 4) = fun _ => 4 * (1 / 4 : ℝ) := by
    ext x; rw [hc]; dsimp only; rw [div_pow, r4, one_pow]; field_simp [(hl x).ne']
  set b' : V → ℝ := fun x => b x + t x with hb'
  have bb : ∀ x, b x ≤ b' x := fun x => by have := t0 x; simp only [hb']; linarith
  set m := ∑ x, |b' x * c x ^ 2| with hm
  have mm : ∀ x, b' x * c x ^ 2 ≤ m := fun x => (le_abs_self _).trans (single_le_sum (f := fun x => |b' x * c x ^ 2|) (fun _ _ => abs_nonneg _) (mem_univ x))
  have l4 : (0 : ℝ) < 1 / 4 := by norm_num
  have e : ∀ (b1 : V → ℝ) (f : (V → ℝ) → ℝ), avg lam b1 K f = ev (nphi (1 / 4) m) (KK K c + Matrix.diagonal fun x => m - b1 x * c x ^ 2) fun φ => f (im (fun (x p : V) => if p = x then c x else 0) φ) := fun b1 f => by
    rw [avg_rs lam b1 K c0, avg_sh _ _ _ m, c4, ev_avg l4]
    congr 1; ext φ; congr 1; ext x; unfold im; simp
  have sy : ∀ d : V → ℝ, ∀ x y, (KK K c + Matrix.diagonal d) x y = (KK K c + Matrix.diagonal d) y x := fun d x y => by
    simp only [Matrix.add_apply, Matrix.diagonal_apply, KK]
    rw [show K x y = K y x from sK.apply y x, mul_comm (c x)]
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  set A : Matrix V V ℝ := KK K c + Matrix.diagonal fun x => m - b' x * c x ^ 2 with hA
  set B : Matrix V V ℝ := KK K c + Matrix.diagonal fun x => m - b x * c x ^ 2 with hB
  have h1 : ∀ x y, 0 ≤ A x y := fun x y => by
    have h1 : 0 ≤ K x y * (c x * c y) := mul_nonneg (hK x y) (mul_pos (c0 x) (c0 y)).le
    simp only [hA, Matrix.add_apply, Matrix.diagonal_apply, KK]
    split_ifs
    · have := mm x; linarith
    · linarith
  have h2 : ∀ x y, A x y ≤ B x y := fun x y => by
    simp only [hA, hB, Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs
    · have := mul_le_mul_of_nonneg_right (bb x) (sq_nonneg (c x)); linarith
    · exact le_rfl
  have m0 : ∀ x p : V, 0 ≤ (if p = x then c x else 0 : ℝ) := fun x p => by split_ifs <;> [exact (c0 x).le; exact le_rfl]
  have P' : Pos (ev (nphi (1 / 4) m) B) (pb (fun (x p : V) => if p = x then c x else 0) y) := Pos.map fun s s0 s1 => by have := P s s0 s1; rw [e b] at this; exact this
  exact (Cmp.map m0 (cmp_phi l4 h1 h2 (sy _) (sy _) (pb_nn m0 y0) (pb_abs m0 hh) P')).congr (fun f _ => e b' f) fun f _ => e b f

end DSTriviality.Urs
