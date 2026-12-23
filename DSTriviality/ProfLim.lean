module

public import DSTriviality.Conc
public import DSTriviality.Profile

/-!
# The Fourier transform at small momenta

`S n` satisfies `Fld`, `a n → 0`.  If `θ(k a) / θ(a) → 1` for every `k > 0` and `a² Fh(π/2, 0, 0, 0) / θ(a) → 0`, then `a² Fh(a p) / θ(a) → 1/|p|²` for every `p ≠ 0`
(`prof_lim`).  Every limit along an ultrafilter satisfies `Prof`.
-/

@[expose] public section

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace DSTriviality.Flat

open Current Hankel

lemma cos_lim {ι : Type*} {l : Filter ι} {a : ι → ℝ} (a0 : ∀ n, a n ≠ 0) (al : Tendsto a l (𝓝 0)) (k : ℝ) :
    Tendsto (fun n => 2 * (1 - Real.cos (a n * k)) / a n ^ 2) l (𝓝 (k ^ 2)) := by
  -- `2 (1 - cos x) = 4 sin²(x/2)`
  have s : Tendsto (fun x : ℝ => k * Real.sinc (x * k / 2)) (𝓝 0) (𝓝 (k * 1)) := by
    have : Continuous fun x : ℝ => k * Real.sinc (x * k / 2) := by
      have := Real.continuous_sinc; fun_prop
    have := this.tendsto 0
    simpa using this
  have := ((s.comp al).pow 2)
  rw [mul_one] at this
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  have e : 1 - Real.cos (a n * k) = 2 * Real.sin (a n * k / 2) ^ 2 := by
    have := Real.cos_two_mul (a n * k / 2)
    rw [show 2 * (a n * k / 2) = a n * k by ring] at this
    have := Real.sin_sq_add_cos_sq (a n * k / 2)
    linarith
  rw [e]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [Real.sinc_of_ne_zero (by have := a0 n; positivity)]
    have := a0 n
    field_simp

/-- Concavity passes to the limit of small angles. -/
lemma conc_lim {ι : Type*} {F : Filter ι} [F.NeBot] {a c : ι → ℝ} (a0 : ∀ n, a n ≠ 0) (al : Tendsto a F (𝓝 0)) (c0 : ∀ n, 0 ≤ c n) {H : ι → ℝ → ℝ}
    (mo : ∀ n x y, Real.cos y ≤ Real.cos x → (1 - Real.cos x) * H n x ≤ (1 - Real.cos y) * H n y)
    (an : ∀ n x y, Real.cos y ≤ Real.cos x → H n y ≤ H n x)
    (co : ∀ n, ∀ p q r l m α β : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 → l * α + m * β = 1 → Real.cos r = l * Real.cos p + m * Real.cos q → H n r ≤ l * α ^ 2 * H n p + m * β ^ 2 * H n q)
    (H0 : ∀ n x, 0 ≤ H n x) {p q r l m α β : ℝ} (l0 : 0 ≤ l) (m0 : 0 < m) (lm : l + m = 1) (ab : l * α + m * β = 1) (e : r ^ 2 = l * p ^ 2 + m * q ^ 2) {P Q R : ℝ}
    (hp : Tendsto (fun n => c n * H n (a n * p)) F (𝓝 P)) (hq : Tendsto (fun n => c n * H n (a n * q)) F (𝓝 Q)) (hr : Tendsto (fun n => c n * H n (a n * r)) F (𝓝 R)) :
    R ≤ l * α ^ 2 * P + m * β ^ 2 * Q := by
  have P0 : 0 ≤ P := ge_of_tendsto' hp fun n => mul_nonneg (c0 n) (H0 _ _)
  have Q0 : 0 ≤ Q := ge_of_tendsto' hq fun n => mul_nonneg (c0 n) (H0 _ _)
  by_cases r0 : r = 0
  · -- the trivial case
    subst r0
    have p2 := sq_nonneg p
    have q2 := sq_nonneg q
    have mq : m * q ^ 2 = 0 := by nlinarith [mul_nonneg l0 p2, mul_nonneg m0.le q2]
    have q0 : q = 0 := by simpa [m0.ne'] using mq
    subst q0
    have RQ : R = Q := tendsto_nhds_unique hr hq
    have lp : l * p ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.1 lp with k | k
    · subst k
      have m1 : m = 1 := by linarith
      subst m1
      have : β = 1 := by linarith
      rw [RQ, this]; simp
    · have p0 : p = 0 := by simpa using k
      subst p0
      have RP : R = P := tendsto_nhds_unique hr hp
      have c : 1 ≤ l * α ^ 2 + m * β ^ 2 := by
        have : (l + m) * (l * α ^ 2 + m * β ^ 2) = (l * α + m * β) ^ 2 + l * m * (α - β) ^ 2 := by ring
        rw [lm, ab, one_mul] at this
        nlinarith [mul_nonneg (mul_nonneg l0 m0.le) (sq_nonneg (α - β))]
      rw [← RP] at P0 ⊢
      rw [← RQ]
      nlinarith [mul_le_mul_of_nonneg_right c P0]
  set X := l * α ^ 2 * P + m * β ^ 2 * Q with hX
  have X0 : 0 ≤ X := by positivity
  have r2 : 0 < r ^ 2 := by positivity
  have key : ∀ ε : ℝ, 0 < ε → R ≤ (1 + ε) * X := fun ε ε0 => by
    set r' := √(1 + ε) * r with hr'
    have e' : r' ^ 2 = (1 + ε) * r ^ 2 := by rw [hr', mul_pow, Real.sq_sqrt (by linarith)]
    have Lr := cos_lim a0 al r
    have Lr' := cos_lim a0 al r'
    have Lp := cos_lim a0 al p
    have Lq := cos_lim a0 al q
    have small : ∀ᶠ n in F, l * (1 - Real.cos (a n * p)) + m * (1 - Real.cos (a n * q)) ≤ 1 - Real.cos (a n * r') := by
      have := ((Lp.const_mul l).add (Lq.const_mul m)).eventually_lt Lr' (by rw [← e, e']; nlinarith)
      filter_upwards [this] with n hn
      have a2 : 0 < a n ^ 2 := by have := a0 n; positivity
      have k : l * (2 * (1 - Real.cos (a n * p)) / a n ^ 2) + m * (2 * (1 - Real.cos (a n * q)) / a n ^ 2) = (2 * (l * (1 - Real.cos (a n * p)) + m * (1 - Real.cos (a n * q)))) / a n ^ 2 := by ring
      rw [k, div_lt_div_iff_of_pos_right a2] at hn
      linarith
    have T1 : Tendsto (fun n => (2 * (1 - Real.cos (a n * r)) / a n ^ 2) * (c n * H n (a n * r))) F (𝓝 (r ^ 2 * R)) := Lr.mul hr
    have T2 : Tendsto (fun n => (2 * (1 - Real.cos (a n * r')) / a n ^ 2) * (l * α ^ 2 * (c n * H n (a n * p)) + m * β ^ 2 * (c n * H n (a n * q)))) F (𝓝 (r' ^ 2 * X)) :=
      Lr'.mul ((hp.const_mul _).add (hq.const_mul _))
    have big : ∀ᶠ n in F, Real.cos (a n * r') ≤ Real.cos (a n * r) := by
      filter_upwards [Lr.eventually_lt Lr' (by rw [e']; nlinarith)] with n hn
      have a2 : 0 < a n ^ 2 := by have := a0 n; positivity
      rw [div_lt_div_iff_of_pos_right a2] at hn
      linarith
    have k := le_of_tendsto_of_tendsto T1 T2 (by
      filter_upwards [small, big] with n hn hb
      have a2 : 0 < a n ^ 2 := by have := a0 n; positivity
      -- the angle `s` with `cos s = l cos + m cos`
      set C := l * Real.cos (a n * p) + m * Real.cos (a n * q) with hC
      have C1 : C ≤ 1 := by nlinarith [Real.cos_le_one (a n * p), Real.cos_le_one (a n * q)]
      have C2 : -1 ≤ C := by nlinarith [Real.neg_one_le_cos (a n * p), Real.neg_one_le_cos (a n * q)]
      have cs : Real.cos (Real.arccos C) = C := Real.cos_arccos C2 C1
      have k1 := co n (a n * p) (a n * q) (Real.arccos C) l m α β l0 m0.le lm ab cs
      have r'c : Real.cos (a n * r') ≤ C := by rw [hC]; nlinarith
      have k2 := an n (Real.arccos C) (a n * r') (by rw [cs]; exact r'c)
      have k3 := mo n _ _ hb
      have w0 : 0 ≤ 1 - Real.cos (a n * r') := by linarith [Real.cos_le_one (a n * r')]
      have k4 := k3.trans (mul_le_mul_of_nonneg_left (k2.trans k1) w0)
      have v0 : 0 ≤ 2 * c n / a n ^ 2 := div_nonneg (mul_nonneg zero_le_two (c0 n)) a2.le
      calc _ = 2 * c n / a n ^ 2 * ((1 - Real.cos (a n * r)) * H n (a n * r)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left k4 v0
        _ = _ := by ring)
    rw [e', mul_assoc, mul_left_comm] at k
    exact le_of_mul_le_mul_left k r2
  have T : Tendsto (fun ε : ℝ => (1 + ε) * X) (𝓝[>] 0) (𝓝 ((1 + 0) * X)) := ((tendsto_const_nhds.add tendsto_id).mul_const X).mono_left nhdsWithin_le_nhds
  rw [add_zero, one_mul] at T
  exact ge_of_tendsto T (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

lemma Fh_ax {S : Z4 → ℝ} (h : Fld S) {x y : ℝ} (e : Real.cos x = Real.cos y) : Fh S ![x, 0, 0, 0] = Fh S ![y, 0, 0, 0] :=
  Fh_cos h _ _ fun j => by fin_cases j; exacts [e, rfl, rfl, rfl]

section seq
variable {S : ℕ → Z4 → ℝ} (hS : ∀ n, Fld (S n)) {a : ℕ → ℝ} (a0 : ∀ n, 0 < a n) (al : Tendsto a atTop (𝓝 0)) (t0 : ∀ n, 0 < Th (S n) (a n))
  (tk : ∀ k : ℝ, 0 < k → Tendsto (fun n => Th (S n) (a n * k) / Th (S n) (a n)) atTop (𝓝 1))

/-- `a² Fh(a p) / θ(a)`. -/
noncomputable def ph (S : ℕ → Z4 → ℝ) (a : ℕ → ℝ) (n : ℕ) (p : Fin 4 → ℝ) : ℝ := a n ^ 2 / Th (S n) (a n) * Fh (S n) fun i => a n * p i

include hS a0 t0 in
lemma ph_nonneg (n : ℕ) (p : Fin 4 → ℝ) : 0 ≤ ph S a n p := mul_nonneg (by have := t0 n; positivity) (Fh_nonneg (hS n) _)

include hS a0 al t0 tk in
lemma ph_axis {k : ℝ} (k0 : 0 < k) : Tendsto (fun n => ph S a n ![k, 0, 0, 0]) atTop (𝓝 (1 / k ^ 2)) := by
  have k2 : k ^ 2 ≠ 0 := by positivity
  have L := (tk k k0).div (cos_lim (fun n => (a0 n).ne') al k) k2
  refine L.congr' ?_
  have ev : ∀ᶠ n in atTop, a n * k < Real.pi := by
    have := al.mul_const k; rw [zero_mul] at this
    exact this.eventually_lt_const Real.pi_pos
  filter_upwards [ev] with n hn
  have ak : 0 < a n * k := mul_pos (a0 n) k0
  have c : 0 < 1 - Real.cos (a n * k) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hn.le ak
    rw [Real.cos_zero] at this; linarith
  have e : (fun i => a n * (![k, 0, 0, 0] : Fin 4 → ℝ) i) = ![a n * k, 0, 0, 0] := by ext i; fin_cases i <;> simp
  have := t0 n
  have := a0 n
  simp only [ph, e, Pi.div_apply]
  conv_lhs => rw [Th]
  field_simp

include hS a0 al t0 tk in
/-- Bounds on `ph`, uniform for large `n`. -/
lemma ph_bd {p : Fin 4 → ℝ} (hp : p ≠ 0) : ∃ x y : ℝ, 0 < x ∧ ∀ᶠ n in atTop, ph S a n p ∈ Set.Icc x y := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |p i|) univ_nonempty
  set b := |p i| with hb
  have b0 : 0 < b := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
    exact (abs_pos.2 hj).trans_le (hi j (mem_univ _))
  have L1 := ph_axis hS a0 al t0 tk (by positivity : 0 < 4 * b)
  have L2 := ph_axis hS a0 al t0 tk b0
  refine ⟨1 / (4 * b) ^ 2 / 2 / 8, 1 / b ^ 2 + 1, by positivity, ?_⟩
  have ev : ∀ᶠ n in atTop, a n * b < Real.pi / 4 := by
    have := al.mul_const b; rw [zero_mul] at this
    exact this.eventually_lt_const (by have := Real.pi_pos; positivity)
  filter_upwards [L1.eventually_const_lt (half_lt_self (by positivity)), L2.eventually_lt_const (lt_add_one _), ev] with n h1 h2 h3
  have ab : 0 < a n * b := mul_pos (a0 n) b0
  have w0 : 0 ≤ a n ^ 2 / Th (S n) (a n) := by have := t0 n; positivity
  have pi0 := Real.pi_pos
  have e : ∀ k : ℝ, (fun i => a n * (![k, 0, 0, 0] : Fin 4 → ℝ) i) = ![a n * k, 0, 0, 0] := fun k => by ext i; fin_cases i <;> simp
  constructor
  · have k1 := Fh_eight (hS n) ab.le h3.le
    have k2 : Fh (S n) ![a n * b, a n * b, a n * b, a n * b] ≤ Fh (S n) fun i => a n * p i := Fh_anti (hS n) _ _ fun j => by
      have e : (![a n * b, a n * b, a n * b, a n * b] : Fin 4 → ℝ) j = a n * b := by fin_cases j <;> rfl
      rw [e]
      refine cos_abs_le ?_ (by rw [abs_of_pos ab]; linarith)
      rw [abs_mul, abs_of_pos (a0 n), abs_of_pos ab]
      exact mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (a0 n).le
    have k3 : ph S a n ![4 * b, 0, 0, 0] ≤ 8 * ph S a n p := by
      unfold ph
      rw [e, show a n * (4 * b) = 4 * (a n * b) by ring]
      have := mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 8))) w0
      linarith
    linarith
  · refine le_trans ?_ h2.le
    unfold ph
    rw [e]
    have ce : Real.cos (a n * p i) = Real.cos (a n * b) := by rw [← Real.cos_abs (a n * p i), abs_mul, abs_of_pos (a0 n)]
    exact mul_le_mul_of_nonneg_left ((Fh_axis (hS n) _ i).trans (Fh_ax (hS n) ce).le) w0

include hS a0 al t0 tk in
/-- **The profile at small momenta.** -/
theorem prof_lim (te : Tendsto (fun n => a n ^ 2 / Th (S n) (a n) * Fh (S n) ![Real.pi / 2, 0, 0, 0]) atTop (𝓝 0)) {p : Fin 4 → ℝ} (hp : p ≠ 0) :
    Tendsto (fun n => ph S a n p) atTop (𝓝 (1 / ∑ i, p i ^ 2)) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  have ex : ∀ p : Fin 4 → ℝ, ∃ y : ℝ, p ≠ 0 → 0 < y ∧ Tendsto (fun n => ph S a n p) U (𝓝 y) := fun p => by
    by_cases hp : p = 0
    · exact ⟨0, fun h => absurd hp h⟩
    · obtain ⟨x, y, x0, ev⟩ := ph_bd hS a0 al t0 tk hp
      have : ((U.map fun n => ph S a n p : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc x y) := le_principal_iff.2 (hU ev)
      obtain ⟨z, hz, h⟩ := isCompact_Icc.ultrafilter_le_nhds _ this
      exact ⟨z, fun _ => ⟨x0.trans_le hz.1, h⟩⟩
  choose P hP using ex
  have w0 : ∀ n, 0 ≤ a n ^ 2 / Th (S n) (a n) := fun n => by have := t0 n; positivity
  have alU := al.mono_left hU
  have an0 : ∀ n, a n ≠ 0 := fun n => (a0 n).ne'
  have e4 : ∀ n (x y z w : ℝ), (fun i => a n * (![x, y, z, w] : Fin 4 → ℝ) i) = ![a n * x, a n * y, a n * z, a n * w] := fun n x y z w => by ext i; fin_cases i <;> rfl
  have ax : ∀ k : ℝ, k ≠ 0 → P ![k, 0, 0, 0] = 1 / k ^ 2 := fun k hk => by
    have h1 := (hP ![k, 0, 0, 0] fun e => hk (congrFun e 0)).2
    have h2 := (ph_axis hS a0 al t0 tk (abs_pos.2 hk)).mono_left hU
    rw [sq_abs] at h2
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    unfold ph
    rw [e4, e4]
    rw [mul_zero, Fh_ax (hS n) (show Real.cos (a n * |k|) = Real.cos (a n * k) by rw [← Real.cos_abs (a n * k), abs_mul, abs_of_pos (a0 n)])]
  -- the bounded term along the diagonal
  have shift : ∀ s t x y : ℝ, Tendsto (fun n => a n ^ 2 / Th (S n) (a n) * Fh (S n) ![a n * s + Real.pi, a n * t + Real.pi, a n * x, a n * y]) U (𝓝 0) := fun s t x y => by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (w0 n) (Fh_nonneg (hS n) _)) ?_ (te.mono_left hU)
    have := alU.mul_const |s|; rw [zero_mul] at this
    filter_upwards [this.eventually_lt_const (by have := Real.pi_pos; positivity : 0 < Real.pi / 2)] with n hn
    refine mul_le_mul_of_nonneg_left ((Fh_axis (hS n) _ 0).trans (Fh_anti (hS n) _ _ fun j => ?_)) (w0 n)
    refine Fin.cases ?_ (fun j => le_rfl) j
    change Real.cos (a n * s + Real.pi) ≤ Real.cos (Real.pi / 2)
    rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_nonpos, ← Real.cos_abs, abs_mul, abs_of_pos (a0 n)]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by have := mul_nonneg (a0 n).le (abs_nonneg s); linarith [Real.pi_pos]) hn.le
  have Pr : Prof fun p => if p = 0 then 1 else P p := by
    have g : ∀ {p}, p ≠ 0 → (if p = 0 then 1 else P p) = P p := fun h => ite_eq_right h
    refine ⟨fun p hp => ?_, fun σ p => ?_, fun p q hpq => ?_, fun b x y z hb => ?_, fun b hb => ?_, fun x y z p q r l m α β l0 m0 lm ab e n => ?_, fun v x y p q r l m α β l0 m0 lm ab e n => ?_⟩
    · rw [g hp]; exact (hP p hp).1
    · by_cases hp : p = 0
      · subst hp; rfl
      · have hp' : (fun i => p (σ i)) ≠ 0 := fun k => hp (funext fun i => by have := congrFun k (σ.symm i); simpa using this)
        rw [g hp, g hp']
        refine tendsto_nhds_unique (hP _ hp').2 ((hP _ hp).2.congr fun n => ?_)
        unfold ph
        rw [← Fh_perm (hS n) σ]
    · by_cases hp : p = 0
      · have hq : q = 0 := funext fun i => by have := hpq i; rw [hp] at this; simpa using this.symm
        rw [hp, hq]
      · have hq : q ≠ 0 := fun k => hp (funext fun i => by have := hpq i; rw [k] at this; simpa using this)
        rw [g hp, g hq]
        refine tendsto_nhds_unique (hP _ hp).2 ((hP _ hq).2.congr fun n => ?_)
        unfold ph
        refine congrArg _ (Fh_cos (hS n) _ _ fun i => ?_)
        rw [← Real.cos_abs (a n * q i), ← Real.cos_abs (a n * p i), abs_mul, abs_mul, hpq]
    · have n1 : ![b, x, y, z] ≠ 0 := fun k => hb (congrFun k 0)
      have n2 : ![b, 0, 0, 0] ≠ 0 := fun k => hb (congrFun k 0)
      rw [g n1, ← ax b hb]
      refine le_of_tendsto_of_tendsto' (hP _ n1).2 (hP _ n2).2 fun n => ?_
      unfold ph
      rw [e4, e4]
      refine mul_le_mul_of_nonneg_left ((Fh_axis (hS n) _ 0).trans (le_of_eq ?_)) (w0 n)
      simp
    · rw [g fun k => hb (congrFun k 0)]; exact ax b hb
    · have ne : ∀ b : ℝ, ![b, x, y, z] ≠ 0 := fun b k => n (funext fun i => congrFun k i.succ)
      rw [g (ne _), g (ne _), g (ne _)]
      have T : ∀ b : ℝ, Tendsto (fun n => a n ^ 2 / Th (S n) (a n) * Fh (S n) ![a n * b, a n * x, a n * y, a n * z]) U (𝓝 (P ![b, x, y, z])) := fun b => by
        have := (hP _ (ne b)).2
        unfold ph at this; simpa only [e4] using this
      refine conc_lim (H := fun n b => Fh (S n) ![b, a n * x, a n * y, a n * z]) an0 alU w0 (fun n b b' h => ?_) (fun n b b' h => ?_)
        (fun n p q r l m α β l0 m0 lm ab hc => Fh_conc (hS n) _ _ _ l0 m0 lm ab hc) (fun n b => Fh_nonneg (hS n) _) l0 m0 lm ab e (T p) (T q) (T r)
      · exact Fh_mono (hS n) (p := ![b, _, _, _]) (q := ![b', _, _, _]) 0 h fun l hl => by
          refine Fin.cases (fun hl => absurd rfl hl) (fun j _ => rfl) l hl
      · exact Fh_one (hS n) (p := ![b, _, _, _]) (q := ![b', _, _, _]) 0 h fun l hl => by
          refine Fin.cases (fun hl => absurd rfl hl) (fun j _ => rfl) l hl
    · have ne : ∀ b : ℝ, ![(b + v) / 2, (b - v) / 2, x, y] ≠ 0 := fun b k => n (by
        have k0 : (b + v) / 2 = 0 := congrFun k 0
        have k1 : (b - v) / 2 = 0 := congrFun k 1
        linarith)
      rw [g (ne _), g (ne _), g (ne _)]
      have T : ∀ b : ℝ, Tendsto (fun n => a n ^ 2 / Th (S n) (a n) * Fd (S n) (a n * b) (a n * v) (a n * x) (a n * y)) U (𝓝 (P ![(b + v) / 2, (b - v) / 2, x, y])) := fun b => by
        have := (hP _ (ne b)).2.add (shift ((b + v) / 2) ((b - v) / 2) x y)
        rw [add_zero] at this
        refine this.congr fun n => ?_
        unfold ph Fd
        rw [e4, ← mul_add]
        have e1 : (a n * b + a n * v) / 2 = a n * ((b + v) / 2) := by ring
        have e2 : (a n * b - a n * v) / 2 = a n * ((b - v) / 2) := by ring
        rw [e1, e2]
      have F2 : ∀ n b, Fd (S n) b (a n * v) (a n * x) (a n * y) = 2 * TF (fun m (y : Fin 3 → ℤ) => S n (dpt m y)) b ![a n * v, a n * x, a n * y] := fun n b => (dg_eq (hS n) _ _ _ _).symm
      refine conc_lim (H := fun n b => Fd (S n) b (a n * v) (a n * x) (a n * y)) an0 alU w0 (fun n b b' h => ?_) (fun n b b' h => ?_)
        (fun n p q r l m α β l0 m0 lm ab hc => Fh_dconc (hS n) _ _ _ l0 m0 lm ab hc) (fun n b => add_nonneg (Fh_nonneg (hS n) _) (Fh_nonneg (hS n) _)) l0 m0 lm ab e (T p) (T q) (T r)
      · beta_reduce; rw [F2, F2]; have := (hS n).dg.mono ![a n * v, a n * x, a n * y] h; linarith
      · beta_reduce; rw [F2, F2]; have := (hS n).dg.anti ![a n * v, a n * x, a n * y] h; linarith
  have := Pr.eq p hp
  rw [ite_eq_right hp] at this
  rw [← this]; exact (hP p hp).2

end seq

end DSTriviality.Flat
