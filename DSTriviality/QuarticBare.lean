import DSTriviality.QuarticLimit

/-!
# The bare mass (claim C of Theorem 6), and the theorem for the reference models

A `Ref` is a finite lattice `φ⁴` system in the variables `χ = φ/Ω`, with a critical reference propagator `G₀`.  Its offsets are `a = 2 - M²`,
and `(2 - a)/√λ` is the bare `κ`.  `quartic_law` states the parts (i), (ii), (iii) of the theorem for a sequence of such systems.
-/

open MeasureTheory Filter Topology Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.PhiFour

open Propagator QuarticLaw

universe u

/-! ### More on the quartic laws -/

lemma qav_inj {V : ℝ} (V0 : 0 < V) {c c' : ℝ} (h : qav V c (fun y => y ^ 2) = qav V c' fun y => y ^ 2) : c = c' := by
  rcases lt_trichotomy c c' with l | l | l
  · exact absurd h (qav_anti V0 l).ne'
  · exact l
  · exact absurd h (qav_anti V0 l).ne

lemma q_int2 {V : ℝ} (V0 : 0 < V) (c : ℝ) (k : ℕ) : Integrable fun y : ℝ => y ^ k * q V c y := q_int V0 c (by fun_prop) (gr_pow k)

lemma qav_nonneg {V : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ qav V c f :=
  div_nonneg (integral_nonneg fun y => mul_nonneg (hf y) (q_pos _ _ _).le) (integral_nonneg fun y => (q_pos _ _ _).le)

lemma qav_pos {V : ℝ} (V0 : 0 < V) (c : ℝ) : 0 < qav V c fun y => y ^ 2 :=
  (qav_nonneg (c + 1) fun y => sq_nonneg y).trans_lt (qav_anti V0 (by linarith))

/-- Integration by parts. -/
lemma qav_ibp {V : ℝ} (V0 : 0 < V) (c : ℝ) : V * qav V c (fun y => y ^ 4) + c * qav V c (fun y => y ^ 2) = 1 := by
  have Z := q_tot V0 c
  have d : ∀ y, HasDerivAt (fun y => y ^ 1 * q V c y) (q V c y - (V * (y ^ 4 * q V c y) + c * (y ^ 2 * q V c y))) y := fun y => by
    have h : HasDerivAt (fun y : ℝ => -(V / 4 * y ^ 4) - c / 2 * y ^ 2) (-(V * y ^ 3) - c * y) y := by
      have := (((hasDerivAt_pow 4 y).const_mul (V / 4)).neg).sub ((hasDerivAt_pow 2 y).const_mul (c / 2))
      refine this.congr_deriv ?_
      push_cast; ring
    have h' := (hasDerivAt_pow 1 y).mul h.exp
    refine h'.congr_deriv ?_
    unfold q; push_cast; ring
  have i := ((q_int2 V0 c 4).const_mul V).add ((q_int2 V0 c 2).const_mul c)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable d ((q_int1 V0 c).sub i) (q_int2 V0 c 1)
  have h' : ∫ y, (q V c y - (V * (y ^ 4 * q V c y) + c * (y ^ 2 * q V c y)))
      = (∫ y, q V c y) - ∫ y, (V * (y ^ 4 * q V c y) + c * (y ^ 2 * q V c y)) := integral_sub (q_int1 V0 c) i
  rw [h', integral_add ((q_int2 V0 c 4).const_mul V) ((q_int2 V0 c 2).const_mul c), integral_const_mul,
    integral_const_mul] at h
  unfold qav
  field_simp
  linarith

lemma qav_cont {V : ℝ} (V0 : 0 < V) : Continuous fun c => qav V c fun y => y ^ 2 := by
  have key : ∀ k : ℕ, Continuous fun c => ∫ y, y ^ k * q V c y := fun k => continuous_iff_continuousAt.2 fun c => by
    refine continuousAt_of_dominated (bound := fun y => ‖y ^ k * q V (c - 1) y‖) (.of_forall fun c => by fun_prop) ?_ (q_int2 V0 (c - 1) k).norm
      (ae_of_all _ fun y => by unfold q; fun_prop)
    filter_upwards [lt_mem_nhds (by linarith : c - 1 < c)] with c' h
    refine ae_of_all _ fun y => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs (q V c' y), Real.norm_eq_abs (q V (c - 1) y), abs_of_pos (q_pos _ _ _), abs_of_pos (q_pos _ _ _)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_right h.le (sq_nonneg y)
    linarith
  have k0 := key 0
  simp only [pow_zero, one_mul] at k0
  exact (key 2).div k0 fun c => (q_tot V0 c).ne'

/-! ### The averaged identity -/

namespace Model
variable {B κ V1 V2 s1 s2 : ℝ} (D : Model.{u} B κ V1 V2 s1 s2)

lemma re_s {t1 t2 : ℝ} (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3) (l : t1 ≤ D.sA a) (r : D.sA a ≤ t2) : (D.re a h0 h3 l r).s = D.sA a :=
  (D.re a h0 h3 l r).s_eq

lemma re_mom4 (hV1 : 0 < V1) (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3) : D.aA a (fun χ => D.Y χ ^ 4) ≤ 3 * D.sA a ^ 2 := by
  have h := (D.re a h0 h3 le_rfl le_rfl).u_nonneg hV1
  unfold Model.u at h
  rw [D.re_s] at h
  exact sub_nonneg.1 h

/-- Bound for `√λ` times `gam`. -/
noncomputable def gg (B V2 r s : ℝ) : ℝ := 13 * r + 27 * B * V2 ^ 2 * s

lemma ward_s (B0 : 0 ≤ B) (hV1 : 0 < V1) : 0 ≤ D.s ∧ |(2 - D.A) * (D.s * D.V) - √D.lam|
    ≤ 6 * (√D.lam + 5 * gg B V2 (√D.lam) D.s) * (D.lam * Qq D.m D.G0 / V1 + B * (√D.lam * (12 * √D.lam + 27 * gg B V2 (√D.lam) D.s)))
      + D.e * (√D.lam + 3 * gg B V2 (√D.lam) D.s) := by
  have P := D.data B0
  have vV1 : V1 ≤ D.V := D.vol1
  have vV2 : D.V ≤ V2 := D.vol2
  have V0 : 0 < D.V := hV1.trans_le vV1
  have r0 : 0 < √D.lam := Real.sqrt_pos.2 D.hl
  have rr := D.r2
  set r := √D.lam with hr
  set S := tot D.m D.G with hS
  have S0 : 0 ≤ S := P.tot0
  have se : D.s = r * (S / D.V ^ 2) := D.s_eq
  have s0 : 0 ≤ D.s := by rw [se]; positivity
  have rS : r * S = D.s * D.V ^ 2 := by rw [se]; field_simp
  refine ⟨s0, ?_⟩
  set g := gam B S with hg
  have g0 : 0 ≤ g := le_trans (by norm_num) P.gam0
  have rg : r * g ≤ gg B V2 r D.s := by
    have e : r * g = 13 * r + 27 * B * (D.s * D.V ^ 2) := by rw [← rS, hg]; unfold gam; ring
    have : 27 * B * (D.s * D.V ^ 2) ≤ 27 * B * (D.s * V2 ^ 2) := by gcongr
    rw [e]; unfold gg; linarith
  have G0 : 0 ≤ gg B V2 r D.s := (mul_nonneg r0.le g0).trans rg
  have Q0 : 0 ≤ Qq D.m D.G0 := sum_nonneg fun w _ => mul_nonneg (D.hm w).le (P.P2 w w)
  have w : |(2 - D.A) * S - D.V| ≤ 2 * def1 D.m D.G0 D.G D.A + D.e * D.V * (1 + 3 * g) := P.ward
  have d : def1 D.m D.G0 D.G D.A ≤ 3 * D.lam * (1 + 5 * g) * (Qq D.m D.G0 + D.V * (B * (12 + 27 * g))) := P.def1_le
  have e1 : (2 - D.A) * (D.s * D.V) - r = r / D.V * ((2 - D.A) * S - D.V) := by rw [se]; field_simp
  rw [e1, abs_mul, abs_of_pos (by positivity)]
  have e0 := D.e0
  have hl := D.hl
  calc _ ≤ r / D.V * (2 * (3 * D.lam * (1 + 5 * g) * (Qq D.m D.G0 + D.V * (B * (12 + 27 * g)))) + D.e * D.V * (1 + 3 * g)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 6 * (r + 5 * (r * g)) * (D.lam * Qq D.m D.G0 / D.V + B * (r * (12 * r + 27 * (r * g)))) + D.e * (r + 3 * (r * g)) := by
        rw [← rr]; field_simp; ring
    _ ≤ _ := by gcongr

/-- The error at the scale of the bare mass. -/
noncomputable def wk (B V1 V2 r p e' s : ℝ) : ℝ :=
  6 * (r + 5 * gg B V2 r s) * (p / V1 + B * (12 * r + 27 * gg B V2 r s)) + (e' * r + 3 * e' * gg B V2 r s)

lemma ward_k (B0 : 0 ≤ B) (hV1 : 0 < V1) : |(2 - D.A) / √D.lam * (D.s * D.V) - 1|
    ≤ wk B V1 V2 (√D.lam) (√D.lam * Qq D.m D.G0) (D.e / √D.lam) D.s := by
  have r0 : 0 < √D.lam := Real.sqrt_pos.2 D.hl
  have rr := D.r2
  have h := (D.ward_s B0 hV1).2
  have e : (2 - D.A) / √D.lam * (D.s * D.V) - 1 = ((2 - D.A) * (D.s * D.V) - √D.lam) / √D.lam := by field_simp
  rw [e, abs_div, abs_of_pos r0, div_le_iff₀ r0]
  refine h.trans (le_of_eq ?_)
  unfold wk
  have : D.lam * Qq D.m D.G0 = √D.lam * (√D.lam * Qq D.m D.G0) := by rw [← mul_assoc, ← sq, rr]
  rw [this]; field_simp

end Model

/-! ### Reference models -/

/-- A lattice system with its critical reference propagator `S2 J`, see `Model`. -/
structure Ref (B κ V1 V2 : ℝ) where
  ι : Type u
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  m : ι → ℝ
  J : Matrix ι ι ℝ
  b : ι → ℝ
  lam : ℝ
  e : ℝ
  hm : ∀ x, 0 < m x
  hJ : EntryNonneg J
  sJ : J.IsSymm
  hl : 0 < lam
  hl1 : lam ≤ 1
  ρ : ι → ℝ
  e0 : 0 ≤ e
  e1 : e ≤ 1
  up : ∀ x, ∑ z, m z * S2 (fun x => lam * m x) b J x z ≤ (1 + e) / 2
  row : ∀ x, |2 * ∑ z, m z * S2 (fun x => lam * m x) b J x z - 1| ≤ ρ x
  small : ∑ x, m x * ρ x ≤ e * ∑ x, m x
  three : ∀ x y, cmp m (S2 (fun x => lam * m x) b J) (cmp m (S2 (fun x => lam * m x) b J) (S2 (fun x => lam * m x) b J)) x y ≤ B
  gap : ∀ f : ι → ℝ, ∑ x, m x * |f x - (∑ z, m z * f z) / ∑ z, m z|
    ≤ κ * (∑ x, m x * |f x - 2 * ∑ z, m z * (S2 (fun x => lam * m x) b J x z * f z)| + ∑ x, m x * (ρ x * |f x|))
  vol1 : V1 ≤ ∑ x, m x
  vol2 : ∑ x, m x ≤ V2

attribute [instance] Ref.fin Ref.dec

namespace Ref
variable {B κ V1 V2 : ℝ} (R : Ref.{u} B κ V1 V2)

/-- `s` at the offset `0`. -/
noncomputable def z : ℝ := √R.lam * (tot R.m (S2 (fun x => R.lam * R.m x) R.b (R.J + Matrix.diagonal fun x => 0 * R.m x)) / (∑ x, R.m x) ^ 2)

/-- The model at the offset `0`; the other offsets are reached by `sA`, `aA`, `cA`, `re`. -/
noncomputable def base : Model.{u} B κ V1 V2 R.z R.z :=
  { ι := R.ι, fin := R.fin, dec := R.dec, m := R.m, J := R.J, b := R.b, lam := R.lam, A := 0, e := R.e, hm := R.hm, hJ := R.hJ, sJ := R.sJ
    hl := R.hl, hl1 := R.hl1, A0 := le_rfl, A3 := by norm_num, ρ := R.ρ, e0 := R.e0, e1 := R.e1, up := R.up, row := R.row, small := R.small
    three := R.three, gap := R.gap, vol1 := R.vol1, vol2 := R.vol2, s1' := le_rfl, s2' := le_rfl }

/-- `⟨Y²⟩` at the offset `a`. -/
noncomputable def s (a : ℝ) : ℝ := R.base.sA a
/-- The expectation of a function of `Y` at the offset `a`. -/
noncomputable def evY (a : ℝ) (f : ℝ → ℝ) : ℝ := R.base.aA a fun χ => f (R.base.Y χ)
/-- `Var X` at the offset `a`. -/
noncomputable def varX (a : ℝ) : ℝ := R.base.cA a R.base.X R.base.X
/-- The reference propagator. -/
noncomputable def G0 : R.ι → R.ι → ℝ := S2 (fun x => R.lam * R.m x) R.b R.J
/-- The volume. -/
noncomputable def V : ℝ := ∑ x, R.m x

lemma s_evY (a : ℝ) : R.s a = R.evY a fun y => y ^ 2 := R.base.sA_eq a

/-- The model at the offset `a`. -/
noncomputable def at' (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3) : Model.{u} B κ V1 V2 (R.s a) (R.s a) := R.base.re a h0 h3 le_rfl le_rfl

lemma at_s (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3) : (R.at' a h0 h3).s = R.s a := R.base.re_s a h0 h3 le_rfl le_rfl

lemma ward_s (B0 : 0 ≤ B) (hV1 : 0 < V1) (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3) : 0 ≤ R.s a ∧ |(2 - a) * (R.s a * R.V) - √R.lam|
    ≤ 6 * (√R.lam + 5 * Model.gg B V2 (√R.lam) (R.s a)) * (R.lam * Qq R.m R.G0 / V1
      + B * (√R.lam * (12 * √R.lam + 27 * Model.gg B V2 (√R.lam) (R.s a)))) + R.e * (√R.lam + 3 * Model.gg B V2 (√R.lam) (R.s a)) := by
  have h := (R.at' a h0 h3).ward_s B0 hV1
  rw [R.at_s] at h; exact h

lemma ward_k (B0 : 0 ≤ B) (hV1 : 0 < V1) (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3) : |(2 - a) / √R.lam * (R.s a * R.V) - 1|
    ≤ Model.wk B V1 V2 (√R.lam) (√R.lam * Qq R.m R.G0) (R.e / √R.lam) (R.s a) := by
  have h := (R.at' a h0 h3).ward_k B0 hV1
  rw [R.at_s] at h; exact h

lemma mom4_le (hV1 : 0 < V1) (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3) : (R.evY a fun y => y ^ 4) ≤ 3 * R.s a ^ 2 := R.base.re_mom4 hV1 a h0 h3

lemma Q0 (B0 : 0 ≤ B) : 0 ≤ R.lam * Qq R.m R.G0 :=
  mul_nonneg R.hl.le (sum_nonneg fun w _ => mul_nonneg (R.hm w).le ((R.base.data B0).P2 w w))

end Ref

section seq
variable {B κ V1 V2 V : ℝ} (B0 : 0 ≤ B) (k0 : 0 ≤ κ) (hV1 : 0 < V1) (R : ℕ → Ref.{u} B κ V1 V2)
  (h1 : Tendsto (fun n => (R n).lam) atTop (𝓝 0)) (h2 : Tendsto (fun n => (R n).lam * Qq (R n).m (R n).G0) atTop (𝓝 0))
  (h3 : Tendsto (fun n => (R n).e) atTop (𝓝 0))
include B0 k0 hV1 h1 h2 h3

/-- At the offset `5/2`, that is `M² = -1/2`, `s` tends to infinity. -/
lemma reach (S : ℝ) (S0 : 0 < S) : ∀ᶠ n in atTop, S ≤ (R n).s (5 / 2) := by
  have hr : Tendsto (fun n => √(R n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  set K1 := 13 + 27 * B * V2 ^ 2 with hK1
  have K10 : 0 ≤ K1 := by positivity
  set k := min (V1 / 2) 1 with hk
  have kp : 0 < k := by positivity
  set o : ℝ × ℝ × ℝ → ℝ := fun p => 6 * (1 + 5 * K1) * (p.2.1 / V1 + B * (p.1 * (12 * p.1 + 27 * (K1 * (p.1 + S))))) + p.2.2 * (1 + 3 * K1) with ho
  have oc : Continuous o := by rw [ho]; fun_prop
  have ot : Tendsto (fun n => o (√(R n).lam, (R n).lam * Qq (R n).m (R n).G0, (R n).e)) atTop (𝓝 0) := by
    have := (oc.tendsto (0, 0, 0)).comp (hr.prodMk_nhds (h2.prodMk_nhds h3))
    simpa [Function.comp_def, ho] using this
  filter_upwards [ot.eventually_lt_const kp] with n hn
  by_contra hS
  rw [not_le] at hS
  obtain ⟨s0, w⟩ := (R n).ward_s B0 hV1 (5 / 2) (by norm_num) (by norm_num)
  have p0 := (R n).Q0 B0
  have vV : V1 ≤ (R n).V := (R n).vol1
  set s := (R n).s (5 / 2) with hs
  have r0 : 0 < √(R n).lam := Real.sqrt_pos.2 (R n).hl
  set r := √(R n).lam with hr'
  set p := (R n).lam * Qq (R n).m (R n).G0 with hp
  have e0 := (R n).e0
  have G1 : Model.gg B V2 r s ≤ K1 * (r + s) := by
    unfold Model.gg; rw [hK1]
    have a1 : 0 ≤ 13 * s := by positivity
    have a2 : 0 ≤ 27 * B * V2 ^ 2 * r := by positivity
    linarith
  have G0 : 0 ≤ Model.gg B V2 r s := by unfold Model.gg; positivity
  have G2 : Model.gg B V2 r s ≤ K1 * (r + S) := G1.trans (mul_le_mul_of_nonneg_left (by linarith) K10)
  have lhs : k * (r + s) ≤ |(2 - 5 / 2) * (s * (R n).V) - r| := by
    have e : (2 - 5 / 2) * (s * (R n).V) - r = -(s * (R n).V / 2 + r) := by ring
    rw [e, abs_neg]
    refine le_trans ?_ (le_abs_self _)
    have b1 : k * r ≤ 1 * r := mul_le_mul_of_nonneg_right (min_le_right _ _) r0.le
    have b2 : k * s ≤ V1 / 2 * s := mul_le_mul_of_nonneg_right (min_le_left _ _) s0
    have b3 : s * V1 ≤ s * (R n).V := mul_le_mul_of_nonneg_left vV s0
    linarith
  have rhs : 6 * (r + 5 * Model.gg B V2 r s) * (p / V1 + B * (r * (12 * r + 27 * Model.gg B V2 r s))) + (R n).e * (r + 3 * Model.gg B V2 r s)
      ≤ o (r, p, (R n).e) * (r + s) := by
    calc _ ≤ 6 * ((1 + 5 * K1) * (r + s)) * (p / V1 + B * (r * (12 * r + 27 * (K1 * (r + S))))) + (R n).e * ((1 + 3 * K1) * (r + s)) := by
          gcongr <;> linarith
      _ = _ := by rw [ho]; ring
  have := le_of_mul_le_mul_right ((lhs.trans w).trans rhs) (by linarith : 0 < r + s)
  linarith

/-- The offset with `⟨Y²⟩ = S` exists. -/
lemma offset {S : ℝ} (S0 : 0 < S) : ∃ a : ℕ → ℝ, ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ 5 / 2 ∧ (R n).s (a n) = S := by
  have hr : Tendsto (fun n => √(R n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  refine Filter.Eventually.choice (r := fun n a => 0 ≤ a ∧ a ≤ 5 / 2 ∧ (R n).s a = S) (l := atTop) ?_
  filter_upwards [reach B0 k0 hV1 R h1 h2 h3 S S0, hr.eventually_le_const (mul_pos S0 hV1)] with n a1 a2
  have z0 : (R n).s 0 ≤ S := ((R n).base.sA_zero hV1).trans (by rw [div_le_iff₀ hV1]; exact a2)
  obtain ⟨a, ⟨b0, b1⟩, h⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 5 / 2) (R n).base.sA_cont.continuousOn ⟨z0, a1⟩
  exact ⟨a, b0, b1, h⟩

variable (h4 : Tendsto (fun n => (R n).lam ^ 2 * Q2 (R n).m (R n).G0) atTop (𝓝 0)) (hV : Tendsto (fun n => (R n).V) atTop (𝓝 V))
  (cjn : ∀ n, ∀ a, 0 ≤ a → a ≤ 5 / 2 → CJN (fun x => (R n).lam * (R n).m x) (R n).b ((R n).J + Matrix.diagonal fun x => a * (R n).m x))
include h4 hV cjn

/-- Claims A and B near offsets with `⟨Y²⟩ → T`. -/
lemma core {T : ℝ} (T0 : 0 < T) : ∃ δ, 0 < δ ∧ ∀ b : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ b n) → Tendsto (fun n => (R n).s (b n)) atTop (𝓝 T) →
    ∃ c, qav V c (fun y => y ^ 2) = T ∧ Tendsto (fun n => (R n).varX (b n)) atTop (𝓝 0) ∧ (∀ θ, 0 ≤ θ → ∀ᶠ n in atTop, 0 ≤ b n - θ * √(R n).lam) ∧
      ∀ θ, -δ < θ → ∀ f : ℝ → ℝ, Continuous f → ∀ C g, Model.Gr f C g →
        Tendsto (fun n => (R n).evY (b n - θ * √(R n).lam) f) atTop (𝓝 (qav V (c + θ * V) f)) := by
  have hr : Tendsto (fun n => √(R n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  have cr0 : 0 ≤ Model.cr B V1 V2 := by unfold Model.cr; positivity
  set δ := 1 / (3 * T * (Model.cr B V1 V2 + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  refine ⟨δ, δ0, fun b hb0 hb => ?_⟩
  obtain ⟨A, hA⟩ := offset B0 k0 hV1 R h1 h2 h3 (by linarith : 0 < 2 * T)
  have σ0 : 0 < 3 / 2 * T := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hA.and (hb0.and ((hb.eventually_lt_const (by linarith : T < 3 / 2 * T)).and
    ((hb.eventually_const_le (by linarith : T / 2 < T)).and
    ((hr.eventually_le_const σ0).and (hr.eventually_lt_const (mul_pos σ0 hV1)))))))
  have t := tendsto_add_atTop_nat N
  have H := fun n => hN (n + N) (Nat.le_add_left _ _)
  set D : ℕ → Model.{u} B κ V1 V2 (T / 2) (2 * T) := fun n => (R (n + N)).base.re (A (n + N)) (H n).1.1 ((H n).1.2.1.trans (by norm_num))
    (by have : (R (n + N)).base.sA (A (n + N)) = 2 * T := (H n).1.2.2
        rw [this]; linarith) (H n).1.2.2.le with hD
  have slack : ∀ n, b (n + N) + δ * √(D n).lam ≤ (D n).A := fun n => by
    obtain ⟨⟨c1, c2, c3⟩, c4, c5, c6, c7, c8⟩ := H n
    set E : Model.{u} B κ V1 V2 (2 * T) (2 * T) := (R (n + N)).base.re (A (n + N)) c1 (c2.trans (by norm_num)) c3.ge c3.le with hE
    have h := E.range_low B0 hV1 σ0 δ0.le (by linarith) (by
      have : Model.cr B V1 V2 * δ / 2 < 1 / (6 * T) := by
        rw [hδ, mul_one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have e : 1 / (2 * T) + 1 / (6 * T) = 1 / (3 / 2 * T) := by field_simp; norm_num
      linarith) c7 (by rwa [div_lt_iff₀ hV1]) c1 le_rfl c3.ge
    by_contra hn
    rw [not_le] at hn
    have h5 : E.sA (A (n + N) - δ * √E.lam) ≤ E.sA (b (n + N)) := E.sA_mono h.1 (by
      change A (n + N) < b (n + N) + δ * √E.lam at hn
      linarith)
    have h6 := h.2.trans h5
    exact absurd c5 (not_lt.2 h6)
  have cj : ∀ n, ∀ a, 0 ≤ a → a ≤ (D n).A → CJN (fun x => (D n).lam * (D n).m x) (D n).b ((D n).KA a) := fun n a a0 aA =>
    cjn (n + N) a a0 (aA.trans (H n).1.2.1)
  have l1 : Tendsto (fun n => (D n).lam) atTop (𝓝 0) := h1.comp t
  have l2 : Tendsto (fun n => (D n).lam * Qq (D n).m (D n).G0) atTop (𝓝 0) := h2.comp t
  have l3 : Tendsto (fun n => (D n).e) atTop (𝓝 0) := h3.comp t
  have l4 : Tendsto (fun n => (D n).lam ^ 2 * Q2 (D n).m (D n).G0) atTop (𝓝 0) := h4.comp t
  have lV : Tendsto (fun n => (D n).V) atTop (𝓝 V) := hV.comp t
  have Th : 0 < T / 2 := by linarith
  obtain ⟨c, e1, -, law⟩ := quartic_limit B0 k0 hV1 Th D l1 l2 l3 l4 cj lV δ0 (fun n => b (n + N)) (.of_forall fun n => (H n).2.1)
    (.of_forall slack) (.of_forall fun n => (H n).2.2.2.1) (hb.comp t)
  have low : ∀ θ, 0 ≤ θ → ∃ σ, 0 < σ ∧ σ ≤ T / 2 ∧ ∀ᶠ n in atTop, 0 ≤ b (n + N) - θ * √(D n).lam ∧ σ ≤ (D n).sA (b (n + N) - θ * √(D n).lam) :=
    fun θ θ0 => by
      obtain ⟨σ, s0, s1, h⟩ := ev_low B0 hV1 Th D l1 θ0
      refine ⟨σ, s0, s1, h.mono fun n hn => hn (b (n + N)) (H n).2.1 ?_ (H n).2.2.2.1⟩
      have := slack n
      have : 0 ≤ δ * √(D n).lam := by positivity
      linarith
  refine ⟨c, e1, ?_, fun θ θ0 => ?_, fun θ hθ f cf C g hf => ?_⟩
  · obtain ⟨σ, s0, s1, h⟩ := low δ δ0.le
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    have t' := tendsto_add_atTop_nat M
    have G := fun n => hM (n + M) (Nat.le_add_left _ _)
    have w := (step_three B0 k0 hV1 s0 (fun n => (D (n + M)).re (D (n + M)).A (D (n + M)).A0 (D (n + M)).A3
      (s1.trans ((D (n + M)).basic B0 hV1 Th).2.2.2.2.1 |>.trans_eq (D (n + M)).sA_self.symm)
      ((D (n + M)).sA_self.trans_le ((D (n + M)).basic B0 hV1 Th).2.2.2.2.2.1))
      (fun n => cj (n + M)) (l1.comp t') (l2.comp t') (l3.comp t') (l4.comp t') δ0 (fun n => b (n + M + N)) (fun n => (G n).1) (fun n => slack _)
      (fun n => (G n).2)).1
    have w' : Tendsto (fun n => (R (n + M + N)).varX (b (n + M + N))) atTop (𝓝 0) := w
    have w2 := (tendsto_add_atTop_iff_nat (f := fun n => (R (n + N)).varX (b (n + N))) M).1 w'
    exact (tendsto_add_atTop_iff_nat (f := fun n => (R n).varX (b n)) N).1 w2
  · obtain ⟨σ, -, -, h⟩ := low θ θ0
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (M + N)] with n hn
    have := (hM (n - N) (by omega)).1
    change 0 ≤ b (n - N + N) - θ * √(R (n - N + N)).lam at this
    rwa [Nat.sub_add_cancel (by omega)] at this
  · exact (tendsto_add_atTop_iff_nat (f := fun n => (R n).evY (b n - θ * √(R n).lam) f) N).1 (law θ hθ f cf C g hf)

/-- Offsets with the same limit of `⟨Y²⟩` differ by `o(√λ)`. -/
lemma close_offsets {T : ℝ} (T0 : 0 < T) {b b' : ℕ → ℝ} (hb0 : ∀ᶠ n in atTop, 0 ≤ b n) (hb : Tendsto (fun n => (R n).s (b n)) atTop (𝓝 T))
    (hb0' : ∀ᶠ n in atTop, 0 ≤ b' n) (hb' : Tendsto (fun n => (R n).s (b' n)) atTop (𝓝 T)) :
    Tendsto (fun n => (b n - b' n) / √(R n).lam) atTop (𝓝 0) := by
  have V0 : 0 < V := hV1.trans_le (ge_of_tendsto' hV fun n => (R n).vol1)
  have r0 : ∀ n, 0 < √(R n).lam := fun n => Real.sqrt_pos.2 (R n).hl
  have one : ∀ {b b' : ℕ → ℝ}, (∀ᶠ n in atTop, 0 ≤ b n) → Tendsto (fun n => (R n).s (b n)) atTop (𝓝 T) → (∀ᶠ n in atTop, 0 ≤ b' n) →
      Tendsto (fun n => (R n).s (b' n)) atTop (𝓝 T) → ∀ ε, 0 < ε → ∀ᶠ n in atTop, (b n - b' n) / √(R n).lam < ε :=
    fun {b b'} hb0 hb hb0' hb' ε ε0 => by
      obtain ⟨δ, δ0, H⟩ := core B0 k0 hV1 R h1 h2 h3 h4 hV cjn T0
      obtain ⟨c, e, -, -, law⟩ := H b hb0 hb
      have l := law ε (by linarith) (fun y => y ^ 2) (by fun_prop) _ _ (gr_pow 2)
      simp only [← Ref.s_evY] at l
      have lt : qav V (c + ε * V) (fun y => y ^ 2) < T := by
        rw [← e]; exact qav_anti V0 (by have := mul_pos ε0 V0; linarith)
      obtain ⟨m, m1, m2⟩ := exists_between lt
      filter_upwards [l.eventually_lt_const m1, hb'.eventually_const_lt m2, hb0'] with n a1 a2 a3
      rw [div_lt_iff₀ (r0 n)]
      by_contra hn
      rw [not_lt] at hn
      have : (R n).s (b' n) ≤ (R n).s (b n - ε * √(R n).lam) := (R n).base.sA_mono a3 (by linarith)
      linarith
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  filter_upwards [one hb0 hb hb0' hb' ε ε0, one hb0' hb' hb0 hb ε ε0] with n a1 a2
  rw [Real.dist_eq, sub_zero, abs_lt]
  refine ⟨?_, a1⟩
  rw [← neg_sub, neg_div] at a2; linarith

/-- A change of the offset by `o(√λ)` does not matter. -/
lemma drift {T : ℝ} (T0 : 0 < T) {b : ℕ → ℝ} (hb0 : ∀ᶠ n in atTop, 0 ≤ b n) (hb : Tendsto (fun n => (R n).s (b n)) atTop (𝓝 T))
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) :
    (∀ᶠ n in atTop, 0 ≤ b n - θ n * √(R n).lam) ∧ Tendsto (fun n => (R n).s (b n - θ n * √(R n).lam)) atTop (𝓝 T) := by
  have V0 : 0 < V := hV1.trans_le (ge_of_tendsto' hV fun n => (R n).vol1)
  have r0 : ∀ n, 0 < √(R n).lam := fun n => Real.sqrt_pos.2 (R n).hl
  obtain ⟨δ, δ0, H⟩ := core B0 k0 hV1 R h1 h2 h3 h4 hV cjn T0
  obtain ⟨c, e, -, low, law⟩ := H b hb0 hb
  have le : ∀ ε, 0 < ε → ∀ᶠ n in atTop, 0 ≤ b n - ε * √(R n).lam ∧ b n - ε * √(R n).lam ≤ b n - θ n * √(R n).lam
      ∧ b n - θ n * √(R n).lam ≤ b n - -ε * √(R n).lam := fun ε ε0 => by
    filter_upwards [low ε ε0.le, hθ.eventually_lt_const ε0, hθ.eventually_const_lt (by linarith : -ε < 0)] with n a1 a2 a3
    have := mul_le_mul_of_nonneg_right a2.le (r0 n).le
    have := mul_le_mul_of_nonneg_right a3.le (r0 n).le
    exact ⟨a1, by linarith, by linarith⟩
  refine ⟨(le 1 one_pos).mono fun n h => h.1.trans h.2.1, ?_⟩
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have cq : Tendsto (fun ε => qav V (c + ε * V) fun y => y ^ 2) (𝓝 0) (𝓝 T) := by
      have := ((qav_cont V0).comp (by fun_prop : Continuous fun ε : ℝ => c + ε * V)).tendsto 0
      simpa [Function.comp_def, e] using this
    obtain ⟨ε, h, ε0⟩ := ((cq.eventually_const_lt hx).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
    have ε0 : 0 < ε := ε0
    have l := law ε (by linarith) (fun y => y ^ 2) (by fun_prop) _ _ (gr_pow 2)
    filter_upwards [l.eventually_const_lt h, le ε ε0] with n a1 a2
    rw [← Ref.s_evY] at a1
    exact a1.trans_le ((R n).base.sA_mono a2.1 a2.2.1)
  · have cq : Tendsto (fun ε => qav V (c + -ε * V) fun y => y ^ 2) (𝓝 0) (𝓝 T) := by
      have := ((qav_cont V0).comp (by fun_prop : Continuous fun ε : ℝ => c + -ε * V)).tendsto 0
      simpa [Function.comp_def, e] using this
    obtain ⟨ε, ⟨h, h'⟩, ε0⟩ := (((cq.eventually_lt_const hx).and (eventually_lt_nhds δ0)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
    have ε0 : 0 < ε := ε0
    have l := law (-ε) (by linarith) (fun y => y ^ 2) (by fun_prop) _ _ (gr_pow 2)
    filter_upwards [l.eventually_lt_const h, le ε ε0] with n a1 a2
    rw [← Ref.s_evY] at a1
    exact ((R n).base.sA_mono (a2.1.trans a2.2.1) a2.2.2).trans_lt a1

/-- The bare mass. -/
lemma bare {T c : ℝ} (T0 : 0 < T) {b : ℕ → ℝ} (hb0 : ∀ᶠ n in atTop, 0 ≤ b n) (hb5 : ∀ᶠ n in atTop, b n ≤ 5 / 2)
    (hb : Tendsto (fun n => (R n).s (b n)) atTop (𝓝 T)) (hc : qav V c (fun y => y ^ 2) = T)
    (h5 : Tendsto (fun n => √(R n).lam * Qq (R n).m (R n).G0) atTop (𝓝 0)) (h6 : Tendsto (fun n => (R n).e / √(R n).lam) atTop (𝓝 0)) :
    Tendsto (fun n => (2 - b n) / √(R n).lam) atTop (𝓝 (c / V)) := by
  have hr : Tendsto (fun n => √(R n).lam) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  have V0 : 0 < V := hV1.trans_le (ge_of_tendsto' hV fun n => (R n).vol1)
  have r0 : ∀ n, 0 < √(R n).lam := fun n => Real.sqrt_pos.2 (R n).hl
  obtain ⟨δ, δ0, H⟩ := core B0 k0 hV1 R h1 h2 h3 h4 hV cjn T0
  obtain ⟨c', e, -, low, law⟩ := H b hb0 hb
  obtain rfl := qav_inj V0 (e.trans hc.symm)
  set K := 810 * B * (27 * B * V2 ^ 2) ^ 2 with hK
  have K0 : 0 ≤ K := by positivity
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  -- a large `θ`
  set K' := (K + 1) / V + 3 with hK'
  have K0' : 0 < K' := by positivity
  set θ := max 0 ((2 * K' / ε + 1 - c') / V) with hθ
  have θ0 : 0 ≤ θ := le_max_left _ _
  have cθ : 2 * K' / ε + 1 ≤ c' + θ * V := by
    have : (2 * K' / ε + 1 - c') / V ≤ θ := le_max_right _ _
    rw [div_le_iff₀ V0] at this; linarith
  set S := qav V (c' + θ * V) (fun y => y ^ 2) with hS
  have S0 : 0 < S := qav_pos V0 _
  have q0 : 0 < 2 * K' / ε := by positivity
  have ibp := qav_ibp V0 (c' + θ * V)
  have m4 : 0 ≤ qav V (c' + θ * V) fun y => y ^ 4 := qav_nonneg _ fun y => by positivity
  have Ssm : K' * S ≤ ε / 2 := by
    have a1 : (c' + θ * V) * S ≤ 1 := by have := mul_nonneg V0.le m4; linarith
    have a2 : 2 * K' / ε * S ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) S0.le).trans a1
    have a3 : 2 * K' / ε * S = K' * S * (2 / ε) := by ring
    rw [a3, ← le_div_iff₀ (by positivity), one_div_div] at a2
    exact a2
  have st := law θ (by linarith) (fun y => y ^ 2) (by fun_prop) _ _ (gr_pow 2)
  have ft := law θ (by linarith) (fun y => y ^ 4) (by fun_prop) _ _ (gr_pow 4)
  have good : ∀ᶠ n in atTop, 0 ≤ b n - θ * √(R n).lam ∧ b n - θ * √(R n).lam ≤ 3 := by
    filter_upwards [low θ θ0, hb5] with n a1 a2
    exact ⟨a1, by have := mul_nonneg θ0 (r0 n).le; linarith⟩
  -- the fourth moment
  have m4' : qav V (c' + θ * V) (fun y => y ^ 4) ≤ 3 * S ^ 2 := by
    refine le_of_tendsto_of_tendsto ft ((st.pow 2).const_mul 3) ?_
    filter_upwards [good] with n a
    have := (R n).mom4_le hV1 _ a.1 a.2
    rwa [Ref.s_evY] at this
  have cR : |c' / V + θ - 1 / (S * V)| ≤ 3 * S := by
    have e1 : c' / V + θ - 1 / (S * V) = ((c' + θ * V) * S - 1) / (S * V) := by field_simp
    have e2 : (c' + θ * V) * S - 1 = -(V * qav V (c' + θ * V) fun y => y ^ 4) := by linarith
    rw [e1, e2, abs_div, abs_neg, abs_of_nonneg (mul_nonneg V0.le m4), abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left m4' V0.le
    calc _ ≤ V * (3 * S ^ 2) := this
      _ = _ := by ring
  -- the averaged identity
  have cw : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Model.wk B V1 V2 p.1 p.2.1 p.2.2.1 p.2.2.2 := by unfold Model.wk Model.gg; fun_prop
  have wt : Tendsto (fun n => Model.wk B V1 V2 (√(R n).lam) (√(R n).lam * Qq (R n).m (R n).G0) ((R n).e / √(R n).lam)
      ((R n).evY (b n - θ * √(R n).lam) fun y => y ^ 2)) atTop (𝓝 (K * S ^ 2)) := by
    have := (cw.tendsto (0, 0, 0, S)).comp (hr.prodMk_nhds (h5.prodMk_nhds (h6.prodMk_nhds st)))
    have e : Model.wk B V1 V2 0 0 0 S = K * S ^ 2 := by unfold Model.wk Model.gg; rw [hK]; ring
    rw [← e]; exact this
  have sV := st.mul hV
  have main : ∀ᶠ n in atTop, |(2 - b n) / √(R n).lam + θ - 1 / (((R n).evY (b n - θ * √(R n).lam) fun y => y ^ 2) * (R n).V)|
      ≤ Model.wk B V1 V2 (√(R n).lam) (√(R n).lam * Qq (R n).m (R n).G0) ((R n).e / √(R n).lam) ((R n).evY (b n - θ * √(R n).lam) fun y => y ^ 2)
        / (((R n).evY (b n - θ * √(R n).lam) fun y => y ^ 2) * (R n).V) := by
    filter_upwards [good, sV.eventually_const_lt (by positivity : 0 < S * V)] with n a p
    have h := (R n).ward_k B0 hV1 _ a.1 a.2
    rw [Ref.s_evY] at h
    set x := ((R n).evY (b n - θ * √(R n).lam) fun y => y ^ 2) * (R n).V with hx
    have rn := r0 n
    have e1 : (2 - b n) / √(R n).lam + θ - 1 / x = ((2 - (b n - θ * √(R n).lam)) / √(R n).lam * x - 1) / x := by field_simp; ring
    rw [e1, abs_div, abs_of_pos p]
    exact div_le_div_of_nonneg_right h p.le
  have SV : S * V ≠ 0 := by positivity
  have lim1 := wt.div sV SV
  have lim2 : Tendsto (fun n => 1 / (((R n).evY (b n - θ * √(R n).lam) fun y => y ^ 2) * (R n).V)) atTop (𝓝 (1 / (S * V))) := tendsto_const_nhds.div sV SV
  have e3 : K * S ^ 2 / (S * V) < (K + 1) / V * S := by
    rw [show K * S ^ 2 / (S * V) = K / V * S by field_simp]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) V0) S0
  filter_upwards [main, lim1.eventually_lt_const e3, (Metric.tendsto_nhds.1 lim2) (ε / 2) (by linarith)] with n a1 a2 a3
  simp only [Pi.div_apply] at a2
  rw [Real.dist_eq] at a3 ⊢
  have a4 := a1.trans a2.le
  have a5 : K' * S = (K + 1) / V * S + 3 * S := by rw [hK']; ring
  obtain ⟨b1, b2⟩ := abs_le.1 a4
  obtain ⟨b3, b4⟩ := abs_lt.1 a3
  obtain ⟨b5, b6⟩ := abs_le.1 cR
  rw [abs_lt]; constructor <;> linarith

/-- **The quartic law of the constant mode** (Theorem 6 for the reference models).  For every `S > 0` there are offsets `a n` with `⟨Y²⟩ = S`, and a
number `c` for which the density `∝ exp(-V y⁴/4 - c y²/2)` has second moment `S`, such that

* (i) `Var X → 0`;
* (ii) at the offsets `a n - θ √λ`, for every real `θ`, the law of `Y` converges to `∝ exp(-V y⁴/4 - (c + θ V) y²/2)`;
* (iii) if moreover `√λ ∑∑ m m G₀² → 0` and `e/√λ → 0`, then the bare `κ = (2 - a n)/√λ` tends to `c/V`, and at a fixed bare `κ` the law of `Y`
  converges to `∝ exp(-V (y⁴/4 + κ y²/2))`. -/
theorem quartic_law {S : ℝ} (S0 : 0 < S) : ∃ (a : ℕ → ℝ) (c : ℝ), (∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ 5 / 2 ∧ (R n).s (a n) = S)
    ∧ qav V c (fun y => y ^ 2) = S
    ∧ Tendsto (fun n => (R n).varX (a n)) atTop (𝓝 0)
    ∧ (∀ θ : ℝ, ∀ f : ℝ → ℝ, Continuous f → ∀ C g, Model.Gr f C g →
        Tendsto (fun n => (R n).evY (a n - θ * √(R n).lam) f) atTop (𝓝 (qav V (c + θ * V) f)))
    ∧ (Tendsto (fun n => √(R n).lam * Qq (R n).m (R n).G0) atTop (𝓝 0) → Tendsto (fun n => (R n).e / √(R n).lam) atTop (𝓝 0) →
        Tendsto (fun n => (2 - a n) / √(R n).lam) atTop (𝓝 (c / V))) := by
  have V0 : 0 < V := hV1.trans_le (ge_of_tendsto' hV fun n => (R n).vol1)
  have r0 : ∀ n, 0 < √(R n).lam := fun n => Real.sqrt_pos.2 (R n).hl
  obtain ⟨a, ha⟩ := offset B0 k0 hV1 R h1 h2 h3 S0
  have a0 : ∀ᶠ n in atTop, 0 ≤ a n := ha.mono fun n h => h.1
  have as : Tendsto (fun n => (R n).s (a n)) atTop (𝓝 S) := tendsto_const_nhds.congr' (ha.mono fun n h => h.2.2.symm)
  obtain ⟨δ, δ0, H⟩ := core B0 k0 hV1 R h1 h2 h3 h4 hV cjn S0
  obtain ⟨c, hc, var, -, law⟩ := H a a0 as
  refine ⟨a, c, ha, hc, var, fun θ f cf C g hf => ?_, fun h5 h6 => bare B0 k0 hV1 R h1 h2 h3 h4 hV cjn S0 a0 (ha.mono fun n h => h.2.1) as hc h5 h6⟩
  rcases le_or_gt 0 θ with θ0 | θ0
  · exact law θ (by linarith) f cf C g hf
  -- a smaller mass
  set S' := qav V (c + θ * V) (fun y => y ^ 2) with hS'
  have S0' : 0 < S' := qav_pos V0 _
  obtain ⟨b, hb⟩ := offset B0 k0 hV1 R h1 h2 h3 S0'
  have b0 : ∀ᶠ n in atTop, 0 ≤ b n := hb.mono fun n h => h.1
  have bs : Tendsto (fun n => (R n).s (b n)) atTop (𝓝 S') := tendsto_const_nhds.congr' (hb.mono fun n h => h.2.2.symm)
  obtain ⟨δ', δ0', H'⟩ := core B0 k0 hV1 R h1 h2 h3 h4 hV cjn S0'
  obtain ⟨c', hc', -, low', law'⟩ := H' b b0 bs
  obtain rfl := qav_inj V0 (hc'.trans hS')
  have t := law' (-θ) (by linarith) (fun y => y ^ 2) (by fun_prop) _ _ (gr_pow 2)
  simp only [← Ref.s_evY] at t
  rw [show c + θ * V + -θ * V = c by ring, hc] at t
  have cl := close_offsets B0 k0 hV1 R h1 h2 h3 h4 hV cjn S0 (low' (-θ) (by linarith)) t a0 as
  obtain ⟨d0, ds⟩ := drift B0 k0 hV1 R h1 h2 h3 h4 hV cjn S0' b0 bs cl
  obtain ⟨c2, hc2, -, -, law2⟩ := H' _ d0 ds
  obtain rfl := qav_inj V0 (hc2.trans hS')
  have := law2 0 (by linarith) f cf C g hf
  simp only [zero_mul, sub_zero, add_zero] at this
  refine this.congr fun n => ?_
  have rn := r0 n
  congr 1
  field_simp; ring

/-- **The law at a fixed bare `κ`** (end of (iii)). -/
theorem quartic_law_bare (h5 : Tendsto (fun n => √(R n).lam * Qq (R n).m (R n).G0) atTop (𝓝 0))
    (h6 : Tendsto (fun n => (R n).e / √(R n).lam) atTop (𝓝 0)) (k : ℝ) {f : ℝ → ℝ} (cf : Continuous f) {C g : ℝ} (hf : Model.Gr f C g) :
    Tendsto (fun n => (R n).evY (2 - k * √(R n).lam) f) atTop (𝓝 (qav V (k * V) f)) := by
  have V0 : 0 < V := hV1.trans_le (ge_of_tendsto' hV fun n => (R n).vol1)
  have r0 : ∀ n, 0 < √(R n).lam := fun n => Real.sqrt_pos.2 (R n).hl
  have S0 := qav_pos V0 (k * V)
  obtain ⟨a, c, ha, hc, -, -, hk⟩ := quartic_law B0 k0 hV1 R h1 h2 h3 h4 hV cjn S0
  obtain rfl := qav_inj V0 hc
  have a0 : ∀ᶠ n in atTop, 0 ≤ a n := ha.mono fun n h => h.1
  have as : Tendsto (fun n => (R n).s (a n)) atTop (𝓝 (qav V (k * V) fun y => y ^ 2)) := tendsto_const_nhds.congr' (ha.mono fun n h => h.2.2.symm)
  have l := (hk h5 h6).const_sub k
  rw [mul_div_cancel_right₀ _ V0.ne', sub_self] at l
  obtain ⟨d0, ds⟩ := drift B0 k0 hV1 R h1 h2 h3 h4 hV cjn S0 a0 as l
  obtain ⟨δ, δ0, H⟩ := core B0 k0 hV1 R h1 h2 h3 h4 hV cjn S0
  obtain ⟨c2, hc2, -, -, law⟩ := H _ d0 ds
  obtain rfl := qav_inj V0 hc2
  have := law 0 (by linarith) f cf C g hf
  simp only [zero_mul, sub_zero, add_zero] at this
  refine this.congr fun n => ?_
  have rn := r0 n
  congr 1
  field_simp; ring

end seq

end DSTriviality.PhiFour
