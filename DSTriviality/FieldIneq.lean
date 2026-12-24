module

public import DSTriviality.FieldCur

/-!
# A lower bound for the curvature of the magnetization

Ising spins on a finite set, with a field that is carried by one more spin `g`.  Write `H_y = K(y,g)`, `M_a = ⟨σ_a⟩`, and `⟨·⟩₀` for the system without the field.  Let
`L(u,v) ≥ 0` be a part of the couplings.  Then (`field_ineq`) for `0 ≤ δ ≤ 1`

`-∑ H_o H_x H_y ⟨σ_o; σ_x; σ_y⟩ ≥ 2δ ∑ L(u,v) χ_u² D(u,v) - 2δ² ∑ L(u,v) L(k,l) ⟨σ_u σ_k⟩₀ X_u X_k E(u,v,k,l)`,

`χ_u = ∑ H_x ⟨σ_u; σ_x⟩`, `X_u = ∑ H_x ⟨σ_u σ_x⟩₀`, `D(u,v) = ∑ H_y ⟨σ_y; σ_u σ_v⟩`,
`E(u,v,k,l) = 4 (M_u M_l ⟨σ_v σ_k⟩₀ + M_u M_k ⟨σ_v σ_l⟩₀ + M_v M_l ⟨σ_u σ_k⟩₀ + M_v M_k ⟨σ_u σ_l⟩₀)`.  This is a version of the inequality of Aizenman and Fernández
(J. Stat. Phys. 44 (1986), Theorem 5.7).  They remove the couplings on a random set of bonds in a cluster; here all of them are weakened by the factor `1 - δ`.
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Derivatives along a line of couplings -/

/-- The correlation for real couplings. -/
noncomputable def co (k : Sym2 S → ℝ) (A : S → ZMod 2) : ℝ := Ir k A / Ir k 0

lemma co_rc (K : Sym2 S → ℝ≥0) (A : S → ZMod 2) : co (fun e => (K e : ℝ)) A = rc K A := (rc_Ir K A).symm

/-- `⟨A; e⟩`. -/
noncomputable def c2 (k : Sym2 S → ℝ) (A B : S → ZMod 2) : ℝ := co k (A + B) - co k A * co k B

/-- `⟨A; B; C⟩`. -/
noncomputable def c3 (k : Sym2 S → ℝ) (A B C : S → ZMod 2) : ℝ :=
  co k (A + B + C) - co k (A + B) * co k C - co k (A + C) * co k B - co k A * co k (B + C) + 2 * (co k A * co k B * co k C)

/-- The couplings `k + t d`. -/
def ln (k d : Sym2 S → ℝ) (t : ℝ) : Sym2 S → ℝ := fun e => k e + t * d e

lemma co_d (k d : Sym2 S → ℝ) (A : S → ZMod 2) (t : ℝ) : HasDerivAt (fun t => co (ln k d t) A) (∑ e, d e * c2 (ln k d t) A (inc e)) t := cor_deriv k d A t

lemma c2_d (k d : Sym2 S → ℝ) (A B : S → ZMod 2) (t : ℝ) : HasDerivAt (fun t => c2 (ln k d t) A B) (∑ e, d e * c3 (ln k d t) A B (inc e)) t := by
  refine ((co_d k d (A + B) t).sub ((co_d k d A t).mul (co_d k d B t))).congr_deriv ?_
  rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold c2 c3; ring

lemma c2_sum_d (k d : Sym2 S → ℝ) (A : S → ZMod 2) (t : ℝ) :
    HasDerivAt (fun t => ∑ e, d e * c2 (ln k d t) A (inc e)) (∑ e, d e * ∑ f, d f * c3 (ln k d t) A (inc e) (inc f)) t :=
  HasDerivAt.fun_sum fun e _ => (c2_d k d A (inc e) t).const_mul (d e)

/-- Taylor's formula with a bound for the second derivative. -/
lemma taylor {f f1 f2 : ℝ → ℝ} {δ c : ℝ} (δ0 : 0 ≤ δ) (h1 : ∀ t, HasDerivAt f (f1 t) t) (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (hc : ∀ t ∈ Set.Icc 0 δ, f2 t ≤ c) :
    f δ ≤ f 0 + δ * f1 0 + c * δ ^ 2 / 2 := by
  have a : ∀ t ∈ Set.Icc 0 δ, f1 t ≤ f1 0 + c * t := by
    have m : AntitoneOn (fun t => f1 t - c * t) (Set.Icc 0 δ) := by
      have D : ∀ t, HasDerivAt (fun t => f1 t - c * t) (f2 t - c) t := fun t => ((h2 t).sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by simp)
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ) (fun t _ => (D t).continuousAt.continuousWithinAt) (fun t _ => (D t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(D t).deriv]; linarith [hc t (interior_subset ht)]
    intro t ht
    have := m (Set.left_mem_Icc.2 δ0) ht ht.1
    simp only [mul_zero, sub_zero] at this; linarith
  have m : AntitoneOn (fun t => f t - (f1 0 * t + c * t ^ 2 / 2)) (Set.Icc 0 δ) := by
    have D : ∀ t, HasDerivAt (fun t => f t - (f1 0 * t + c * t ^ 2 / 2)) (f1 t - (f1 0 + c * t)) t := fun t => by
      have e := (h1 t).sub (((hasDerivAt_id t).const_mul (f1 0)).add (((hasDerivAt_pow 2 t).const_mul c).div_const 2))
      refine e.congr_deriv ?_
      simp; ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ) (fun t _ => (D t).continuousAt.continuousWithinAt) (fun t _ => (D t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(D t).deriv]; linarith [a t (interior_subset ht)]
  have := m (Set.left_mem_Icc.2 δ0) (Set.right_mem_Icc.2 δ0) δ0
  simp only [mul_zero, sub_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at this
  linarith

/-! ### The inequalities for real numbers -/

section reals
variable (K : Sym2 S → ℝ≥0) (g : S)

lemma rc_nn (A : S → ZMod 2) : 0 ≤ rc K A := ENNReal.toReal_nonneg

/-- `⟨σ_y; σ_u⟩` as a real number. -/
noncomputable def rt (y u : S) : ℝ := (tr K g y u).toReal
/-- `⟨σ_A⟩₀` as a real number. -/
noncomputable def rz (A : S → ZMod 2) : ℝ := (G0 K g A).toReal

lemma G0_top (A : S → ZMod 2) : G0 K g A ≠ ∞ := ne_top_of_le_ne_top (cr_top K A) (G0_le K g A)
lemma tr_top (y u : S) : tr K g y u ≠ ∞ := ne_top_of_le_ne_top (G0_top K g _) (tr_le K g y u)
lemma rt_nn (y u : S) : 0 ≤ rt K g y u := ENNReal.toReal_nonneg
lemma rz_nn (A : S → ZMod 2) : 0 ≤ rz K g A := ENNReal.toReal_nonneg
lemma rt_le (y u : S) : rt K g y u ≤ rz K g (dl y + dl u) := ENNReal.toReal_mono (G0_top K g _) (tr_le K g y u)

lemma rt_eq (y u : S) : rt K g y u = rc K (dl y + dl u) - rc K (dl y + dl g) * rc K (dl u + dl g) := by
  have h := congrArg ENNReal.toReal (tr_eq K g y u)
  rw [ENNReal.toReal_add (tr_top K g y u) (ENNReal.mul_ne_top (cr_top K _) (cr_top K _)), ENNReal.toReal_mul] at h
  unfold rt rc; linarith

lemma Tg_top (y : S) (A : S → ZMod 2) : Tg K g y A ≠ ∞ := ep_top K fun _ _ => by split_ifs <;> simp

lemma Tg_eq (y : S) (A : S → ZMod 2) : (Tg K g y A).toReal = rc K (dl y + dl g + A) - rc K (dl y + dl g) * rc K A := by
  have h : (Tg K g y A + cr K (dl y + dl g) * cr K A).toReal = _ := congrArg ENNReal.toReal (sep K g y A)
  rw [ENNReal.toReal_add (Tg_top K g y A) (ENNReal.mul_ne_top (cr_top K _) (cr_top K _)), ENNReal.toReal_mul] at h
  unfold rc; linarith

/-- `tri_le` for real numbers. -/
lemma tri_real (y u v k l : S) : c3 (fun e => (K e : ℝ)) (dl y + dl g) (dl u + dl v) (dl k + dl l)
    ≤ 2 * (rt K g y u * (rz K g (dl v + dl k) * rc K (dl l + dl g) + rz K g (dl v + dl l) * rc K (dl k + dl g))
      + rt K g y v * (rz K g (dl u + dl k) * rc K (dl l + dl g) + rz K g (dl u + dl l) * rc K (dl k + dl g))
      + rt K g y k * (rz K g (dl l + dl u) * rc K (dl v + dl g) + rz K g (dl l + dl v) * rc K (dl u + dl g))
      + rt K g y l * (rz K g (dl k + dl u) * rc K (dl v + dl g) + rz K g (dl k + dl v) * rc K (dl u + dl g))) := by
  have h := tri_le K g y u v k l
  obtain ⟨q, hq⟩ : ∃ q : (S → ZMod 2) → ℝ≥0, ∀ A, cr K A = q A := ⟨fun A => (cr K A).toNNReal, fun A => (ENNReal.coe_toNNReal (cr_top K A)).symm⟩
  obtain ⟨z, hz⟩ : ∃ q : (S → ZMod 2) → ℝ≥0, ∀ A, G0 K g A = q A := ⟨fun A => (G0 K g A).toNNReal, fun A => (ENNReal.coe_toNNReal (G0_top K g A)).symm⟩
  obtain ⟨t, ht⟩ : ∃ q : S → ℝ≥0, ∀ u, tr K g y u = q u := ⟨fun A => (tr K g y A).toNNReal, fun A => (ENNReal.coe_toNNReal (tr_top K g y A)).symm⟩
  obtain ⟨T, hT⟩ : ∃ q : (S → ZMod 2) → ℝ≥0, ∀ A, Tg K g y A = q A := ⟨fun A => (Tg K g y A).toNNReal, fun A => (ENNReal.coe_toNNReal (Tg_top K g y A)).symm⟩
  have e1 := Tg_eq K g y (dl u + dl v)
  have e2 := Tg_eq K g y (dl k + dl l)
  have e3 := Tg_eq K g y (dl u + dl v + (dl k + dl l))
  simp only [hq, hz, ht, hT] at h
  unfold c3
  simp only [co_rc]
  unfold rc at *
  unfold rt rz
  simp only [hq, hz, ht, hT, ENNReal.coe_toReal] at *
  have h' : (T (dl u + dl v + (dl k + dl l)) : ℝ) ≤ _ := NNReal.coe_le_coe.2 (by exact_mod_cast h)
  push_cast at h'
  rw [add_assoc (dl y + dl g) (dl u + dl v)]
  have m1 := congrArg (· * (q (dl k + dl l) : ℝ)) e1
  have m2 := congrArg (· * (q (dl u + dl v) : ℝ)) e2
  linarith

open Classical in
/-- `⟨σ_o σ_x⟩` with the cluster of `o` free of `g`, and `σ_y` off the cluster. -/
noncomputable def bet (o x y : S) : ℝ≥0∞ := ep K (dl o + dl x) 0 fun n n' => if g ∈ cl o (n + n') then 0 else cT K (cl o (n + n')) (dl y + dl g)

lemma bet_le (o x y : S) : bet K g o x y ≤ cr K (dl y + dl g) * tr K g o x := by
  unfold tr
  rw [← ep_mulc]
  refine ep_mono K fun n n' _ _ => ?_
  by_cases h : g ∈ cl o (n + n')
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right fun k => h (mem_cl.2 k), mul_one]; exact cT_le K _ _

lemma bet_top (o x y : S) : bet K g o x y ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (cr_top K _) (tr_top K g _ _)) (bet_le K g o x y)

open Classical in
/-- The third truncated function, by the effect of a cluster on the magnetization. -/
lemma three_le (o x y : S) : c3 (fun e => (K e : ℝ)) (dl o + dl g) (dl x + dl g) (dl y + dl g)
    ≤ (bet K g o x y).toReal - rt K g o x * rc K (dl y + dl g) + ((bet K g o y x).toReal - rt K g o y * rc K (dl x + dl g)) := by
  have part : ∀ x y : S, ep K (dl o + dl g + (dl x + dl y)) 0 (fun n n' => if cl o (n + n') ∈ ({T | g ∉ T ∧ y ∉ T} : Finset (Finset S)) then 1 else 0) ≤ bet K g o x y := fun x y => by
    rw [show (dl o + dl g + (dl x + dl y) : S → ZMod 2) = dl o + dl x + (dl y + dl g) by abel, one_in K o x _ _ fun T hT => by
      have := (mem_filter.1 hT).2; exact zero2 this.2 this.1]
    refine ep_mono K fun n n' _ _ => ?_
    by_cases h : g ∈ cl o (n + n')
    · simp [h]
    · rw [ite_eq_right h]; split_ifs
      · exact le_rfl
      · exact zero_le
  have p1 := part x y
  have p2 := part y x
  rw [add_comm (dl y) (dl x)] at p2
  have h : Tg K g o (dl x + dl y) ≤ bet K g o x y + bet K g o y x := by
    refine le_trans ?_ (add_le_add p1 p2)
    rw [← ep_add]
    refine ep_mono K fun n n' h1 h2 => ?_
    have ev := parity4 (y := o) h1 h2
    simp only [Pi.add_apply, sum_add_distrib, dl_sum, cl_self, ite_true] at ev
    simp only [mem_filter, mem_univ, true_and, ← mem_cl]
    by_cases a : g ∈ cl o (n + n') <;> by_cases b : x ∈ cl o (n + n') <;> by_cases c : y ∈ cl o (n + n') <;> simp [a, b, c] at ev ⊢
    exact absurd ev (by decide)
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨bet_top K g o x y, bet_top K g o y x⟩) h
  rw [ENNReal.toReal_add (bet_top K g o x y) (bet_top K g o y x), Tg_eq] at h'
  rw [rt_eq, rt_eq]
  unfold c3
  simp only [co_rc]
  have c : ∀ a b : S, (dl a + dl g + (dl b + dl g) : S → ZMod 2) = dl a + dl b := fun a b => by
    rw [add_add_add_comm, two, add_zero]
  rw [show (dl o + dl g + (dl x + dl g) + (dl y + dl g) : S → ZMod 2) = dl o + dl g + (dl x + dl y) by
    rw [add_assoc, c], c, c, c]
  linarith

/-- The inequality of Griffiths, Hurst and Sherman. -/
lemma three_np (o x y : S) : c3 (fun e => (K e : ℝ)) (dl o + dl g) (dl x + dl g) (dl y + dl g) ≤ 0 := by
  have b : ∀ x y, (bet K g o x y).toReal ≤ rt K g o x * rc K (dl y + dl g) := fun x y => by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (cr_top K _) (tr_top K g _ _)) (bet_le K g o x y)
    rw [ENNReal.toReal_mul, mul_comm] at this
    exact this
  linarith [three_le K g o x y, b x y, b y x]

end reals

/-! ### Consequences of the inequality of Griffiths, Hurst and Sherman -/

section line
variable (K : Sym2 S → ℝ≥0) (g : S)

/-- The couplings `K - t d` for `0 ≤ t ≤ 1` and `0 ≤ d ≤ K`. -/
noncomputable def low (d : Sym2 S → ℝ) (t : ℝ) (e : Sym2 S) : ℝ≥0 := (K e - t * d e).toNNReal

variable {K} in
omit [Fintype S] [DecidableEq S] in
lemma low_co {d : Sym2 S → ℝ} (d0 : ∀ e, 0 ≤ d e) (dK : ∀ e, d e ≤ K e) {t : ℝ} (t1 : t ≤ 1) :
    ln (fun e => (K e : ℝ)) (fun e => -d e) t = fun e => (low K d t e : ℝ) := by
  ext e
  have : t * d e ≤ d e := mul_le_of_le_one_left (d0 e) t1
  rw [low, Real.coe_toNNReal _ (by linarith [dK e])]
  unfold ln; ring

omit [Fintype S] [DecidableEq S] in
lemma low_le {d : Sym2 S → ℝ} (d0 : ∀ e, 0 ≤ d e) {t : ℝ} (t0 : 0 ≤ t) (e : Sym2 S) : low K d t e ≤ K e :=
  Real.toNNReal_le_iff_le_coe.2 (by have := mul_nonneg t0 (d0 e); linarith)

omit [Fintype S] [DecidableEq S] in
lemma low_zero (d : Sym2 S → ℝ) : low K d 0 = K := by ext e; simp [low]

/-- The field part of the couplings. -/
noncomputable def fd (e : Sym2 S) : ℝ := if g ∈ e then K e else 0

/-- A sum over the edges at `g`. -/
lemma sum_fd (f : (S → ZMod 2) → ℝ) : ∑ e, fd K g e * f (inc e) = ∑ y, (K s(y, g) : ℝ) * f (dl y + dl g) := by
  have inj : Function.Injective fun y : S => s(y, g) := fun a b h => by
    rcases Sym2.eq_iff.1 h with h | h
    · exact h.1
    · exact h.1.trans h.2
  rw [← sum_subset (subset_univ (univ.image fun y : S => s(y, g)))]
  · rw [sum_image fun a _ b _ h => inj h]
    refine sum_congr rfl fun y _ => ?_
    simp [fd]
  · intro e _ he
    have : g ∉ e := fun h => he (by
      obtain ⟨y, rfl⟩ := h
      exact mem_image.2 ⟨y, mem_univ _, Sym2.eq_swap⟩)
    simp [fd, this]

lemma dl_gg (a b : S) : (dl a + dl g + (dl b + dl g) : S → ZMod 2) = dl a + dl b := by rw [add_add_add_comm, two, add_zero]

/-- **The response is at most the magnetization**: `∑ H_y ⟨σ_a; σ_y⟩ ≤ ⟨σ_a⟩`. -/
theorem resp_le {a : S} (ha : a ≠ g) : ∑ y, (K s(y, g) : ℝ) * rt K g y a ≤ rc K (dl a + dl g) := by
  have d0 : ∀ e, 0 ≤ fd K g e := fun e => by unfold fd; split_ifs <;> simp
  have dK : ∀ e, fd K g e ≤ K e := fun e => by unfold fd; split_ifs <;> simp
  set k : Sym2 S → ℝ := fun e => K e
  set d : Sym2 S → ℝ := fun e => -fd K g e
  have h := taylor (f := fun t => co (ln k d t) (dl a + dl g)) (δ := 1) (c := 0) zero_le_one (fun t => co_d k d _ t) (fun t => c2_sum_d k d _ t) fun t ht => by
    rw [low_co d0 dK ht.2]
    have s1 : ∀ e, d e * ∑ f, d f * c3 (fun e => (low K (fd K g) t e : ℝ)) (dl a + dl g) (inc e) (inc f)
        = fd K g e * (fun A => ∑ y, (K s(y, g) : ℝ) * c3 (fun e => (low K (fd K g) t e : ℝ)) (dl a + dl g) A (dl y + dl g)) (inc e) := fun e => by
      dsimp only
      rw [← sum_fd K g fun B => c3 (fun e => (low K (fd K g) t e : ℝ)) (dl a + dl g) (inc e) B]
      simp only [d, neg_mul, sum_neg_distrib, mul_neg, neg_neg]
    rw [sum_congr rfl fun e _ => s1 e, sum_fd K g fun A => ∑ y, (K s(y, g) : ℝ) * c3 (fun e => (low K (fd K g) t e : ℝ)) (dl a + dl g) A (dl y + dl g)]
    refine sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (three_np _ g a x y))
  have l0 : ln k d 0 = k := by ext e; simp [ln]
  have s2 : ∑ e, d e * c2 k (dl a + dl g) (inc e) = -∑ y, (K s(y, g) : ℝ) * rt K g y a := by
    have := sum_fd K g fun B => c2 k (dl a + dl g) B
    simp only [d, neg_mul, sum_neg_distrib]
    rw [this]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [rt_eq, c2, co_rc, co_rc, co_rc, dl_gg, add_comm (dl a) (dl y)]; ring
  -- without the field the magnetization is zero
  have z : co (ln k d 1) (dl a + dl g) = 0 := by
    rw [low_co d0 dK le_rfl, co_rc]
    unfold rc
    have : low K (fd K g) 1 = Kof K (touch {g}) := by
      ext e
      by_cases h : g ∈ e <;> simp [low, fd, Kof, mem_touch, h]
    have h1 : (dl a + dl g : S → ZMod 2) g = 1 := by simp [dl, Ne.symm ha]
    have h2 := cT_in K (T := {g}) (A := dl a + dl g) (mem_singleton_self g) (by rw [h1]; exact one_ne_zero)
    rw [this, ← cT_Kof, h2, ENNReal.toReal_zero]
  simp only [l0, z, s2, co_rc, zero_mul, zero_div, add_zero, k] at h
  linarith

end line

/-! ### Weaker couplings on a cluster -/

section weak
variable (K : Sym2 S → ℝ≥0) (g : S)

open Classical in
/-- Griffiths' second inequality. -/
lemma cr_mul_le (A B : S → ZMod 2) : cr K A * cr K B ≤ cr K (A + B) := by
  have sw := switch_depleted inc K ∅ (A + B) 0 B fun _ => 1
  have o : ∀ n : Sym2 S → ℕ, off ∅ n = 1 := fun n => by simp [off]
  simp only [o, one_mul, zero_add, add_assoc, two, add_zero] at sw
  rw [← ep_one, show cr K (A + B) = ep K (A + B) 0 fun _ _ => 1 by rw [ep_one, cr_zero, mul_one]]
  calc _ ≤ ep K A B fun n n' => if Cut inc ∅ ∅ B (n + n') then 1 else 0 := ep_mono K fun n n' _ h2 => by
        rw [ite_eq_left ⟨n', fun e => Nat.le_add_left _ _, h2, by simp, by simp⟩]
    _ = ep K (A + B) 0 fun n n' => if Cut inc ∅ ∅ B (n + n') then 1 else 0 := by unfold ep; rw [sw]
    _ ≤ _ := ep_mono K fun _ _ _ _ => by split_ifs <;> simp

lemma c2_nn (A B : S → ZMod 2) : 0 ≤ c2 (fun e => (K e : ℝ)) A B := by
  have h := ENNReal.toReal_mono (cr_top K _) (cr_mul_le K A B)
  rw [ENNReal.toReal_mul] at h
  unfold c2; simp only [co_rc]; unfold rc; linarith

variable {K} in
/-- Correlations grow with the couplings. -/
theorem rc_mono {K' : Sym2 S → ℝ≥0} (h : ∀ e, K' e ≤ K e) (A : S → ZMod 2) : rc K' A ≤ rc K A := by
  set d : Sym2 S → ℝ := fun e => K e - K' e
  have d0 : ∀ e, 0 ≤ d e := fun e => sub_nonneg.2 (NNReal.coe_le_coe.2 (h e))
  have m : MonotoneOn (fun t => co (ln (fun e => (K' e : ℝ)) d t) A) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t _ => (co_d _ d A t).continuousAt.continuousWithinAt) (fun t _ => (co_d _ d A t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(co_d _ d A t).deriv]
    obtain ⟨q, hq⟩ : ∃ q : Sym2 S → ℝ≥0, ∀ e, (q e : ℝ) = t * d e := ⟨fun e => (t * d e).toNNReal, fun e => Real.coe_toNNReal _ (mul_nonneg ht.1.le (d0 e))⟩
    have e : ln (fun e => (K' e : ℝ)) d t = fun e => ((K' e + q e : ℝ≥0) : ℝ) := by ext e; rw [NNReal.coe_add, hq]; rfl
    rw [e]
    exact sum_nonneg fun e _ => mul_nonneg (d0 e) (c2_nn _ _ _)
  have := m (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have e0 : ln (fun e => (K' e : ℝ)) d 0 = fun e => (K' e : ℝ) := by ext e; simp [ln]
  have e1 : ln (fun e => (K' e : ℝ)) d 1 = fun e => (K e : ℝ) := by ext e; simp [ln, d]
  dsimp only at this
  rwa [e0, e1, co_rc, co_rc] at this

variable {K} in
lemma rz_mono {K' : Sym2 S → ℝ≥0} (h : ∀ e, K' e ≤ K e) (A : S → ZMod 2) : rz K' g A ≤ rz K g A := by
  unfold rz G0
  rw [cT_Kof, cT_Kof]
  exact rc_mono (fun e => by unfold Kof; split_ifs; exacts [le_rfl, h e]) A

variable (L : S → S → ℝ≥0)

/-- The couplings of `L` with the first end in `T`, as a function on edges. -/
noncomputable def dT (T : Finset S) (e : Sym2 S) : ℝ := ∑ u, ∑ v, if e = s(u, v) then (if u ∈ T then (L u v : ℝ) else 0) else 0

lemma dT_nn (T : Finset S) (e : Sym2 S) : 0 ≤ dT L T e := sum_nonneg fun u _ => sum_nonneg fun v _ => by split_ifs <;> simp

lemma sum_dT (T : Finset S) (f : (S → ZMod 2) → ℝ) : ∑ e, dT L T e * f (inc e) = ∑ u, ∑ v, (if u ∈ T then (L u v : ℝ) else 0) * f (dl u + dl v) := by
  unfold dT
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single s(u, v)]
  · simp
  · intro e _ he; simp [he]
  · intro h; exact absurd (mem_univ _) h

/-- `∑ H_y ⟨σ_y; σ_u σ_v⟩`. -/
noncomputable def Df (u v : S) : ℝ := ∑ y, (K s(y, g) : ℝ) * c2 (fun e => (K e : ℝ)) (dl y + dl g) (dl u + dl v)

/-- The products in the bound for the third truncated function. -/
noncomputable def Ef (u v k l : S) : ℝ :=
  4 * (rc K (dl u + dl g) * rc K (dl l + dl g) * rz K g (dl v + dl k) + rc K (dl u + dl g) * rc K (dl k + dl g) * rz K g (dl v + dl l)
    + rc K (dl v + dl g) * rc K (dl l + dl g) * rz K g (dl u + dl k) + rc K (dl v + dl g) * rc K (dl k + dl g) * rz K g (dl u + dl l))

lemma Df_nn (u v : S) : 0 ≤ Df K g u v := sum_nonneg fun _ _ => mul_nonneg (NNReal.coe_nonneg _) (c2_nn _ _ _)

lemma Ef_nn (u v k l : S) : 0 ≤ Ef K g u v k l := by
  unfold Ef
  have a := fun A => rc_nn K A
  have b := fun A => rz_nn K g A
  have m : ∀ A B C, 0 ≤ rc K A * rc K B * rz K g C := fun A B C => mul_nonneg (mul_nonneg (a A) (a B)) (b C)
  linarith [m (dl u + dl g) (dl l + dl g) (dl v + dl k), m (dl u + dl g) (dl k + dl g) (dl v + dl l), m (dl v + dl g) (dl l + dl g) (dl u + dl k), m (dl v + dl g) (dl k + dl g) (dl u + dl l)]

/-- The sum of `tri_real` over `y`. -/
lemma tri_sum {u v k l : S} (hu : u ≠ g) (hv : v ≠ g) (hk : k ≠ g) (hl : l ≠ g) :
    ∑ y, (K s(y, g) : ℝ) * c3 (fun e => (K e : ℝ)) (dl y + dl g) (dl u + dl v) (dl k + dl l) ≤ Ef K g u v k l := by
  set H : S → ℝ := fun y => K s(y, g)
  have H0 : ∀ y, 0 ≤ H y := fun y => NNReal.coe_nonneg _
  set M : S → ℝ := fun a => rc K (dl a + dl g)
  have M0 : ∀ a, 0 ≤ M a := fun a => rc_nn K _
  set z : S → S → ℝ := fun a b => rz K g (dl a + dl b)
  have z0 : ∀ a b, 0 ≤ z a b := fun a b => rz_nn K g _
  have zs : ∀ a b, z a b = z b a := fun a b => by simp only [z, add_comm]
  calc _ ≤ ∑ y, H y * (2 * (rt K g y u * (z v k * M l + z v l * M k) + rt K g y v * (z u k * M l + z u l * M k)
          + rt K g y k * (z l u * M v + z l v * M u) + rt K g y l * (z k u * M v + z k v * M u))) := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (tri_real K g y u v k l) (H0 y)
    _ = 2 * ((∑ y, H y * rt K g y u) * (z v k * M l + z v l * M k) + (∑ y, H y * rt K g y v) * (z u k * M l + z u l * M k)
          + (∑ y, H y * rt K g y k) * (z l u * M v + z l v * M u) + (∑ y, H y * rt K g y l) * (z k u * M v + z k v * M u)) := by
        simp only [sum_mul, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring
    _ ≤ 2 * (M u * (z v k * M l + z v l * M k) + M v * (z u k * M l + z u l * M k) + M k * (z l u * M v + z l v * M u) + M l * (z k u * M v + z k v * M u)) := by
        have p : ∀ a b c d, 0 ≤ z a b * M c + z a d * M b := fun a b c d => add_nonneg (mul_nonneg (z0 _ _) (M0 _)) (mul_nonneg (z0 _ _) (M0 _))
        have p' : ∀ a b c d e f, 0 ≤ z a b * M c + z d e * M f := fun a b c d e f => add_nonneg (mul_nonneg (z0 _ _) (M0 _)) (mul_nonneg (z0 _ _) (M0 _))
        gcongr
        · exact p' _ _ _ _ _ _
        · exact resp_le K g hu
        · exact p' _ _ _ _ _ _
        · exact resp_le K g hv
        · exact p' _ _ _ _ _ _
        · exact resp_le K g hk
        · exact p' _ _ _ _ _ _
        · exact resp_le K g hl
    _ = _ := by
        rw [zs l u, zs l v, zs k u, zs k v]
        change _ = 4 * (M u * M l * z v k + M u * M k * z v l + M v * M l * z u k + M v * M k * z u l)
        ring

lemma sum_Df (T : Finset S) : ∑ y, (K s(y, g) : ℝ) * ∑ e, dT L T e * c2 (fun e => (K e : ℝ)) (dl y + dl g) (inc e) = ∑ u, ∑ v, (if u ∈ T then (L u v : ℝ) else 0) * Df K g u v := by
  have h : ∀ y, ∑ e, dT L T e * c2 (fun e => (K e : ℝ)) (dl y + dl g) (inc e) = _ := fun y => sum_dT L T fun B => c2 (fun e => (K e : ℝ)) (dl y + dl g) B
  simp only [h, mul_sum, Df]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

set_option maxHeartbeats 1000000 in
variable {K g L} in
/-- **The effect of a cluster `T` on the magnetization.** -/
theorem clus_le (hL : ∀ e, (∑ u, ∑ v, if e = s(u, v) then L u v else 0) ≤ K e) (Lg : ∀ u v, L u v ≠ 0 → u ≠ g ∧ v ≠ g) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (T : Finset S) :
    ∑ y, (K s(y, g) : ℝ) * (cT K T (dl y + dl g)).toReal + δ * ∑ u, ∑ v, (if u ∈ T then (L u v : ℝ) else 0) * Df K g u v
      ≤ ∑ y, (K s(y, g) : ℝ) * rc K (dl y + dl g)
        + δ ^ 2 / 2 * ∑ u, ∑ v, (if u ∈ T then (L u v : ℝ) else 0) * ∑ k, ∑ l, (if k ∈ T then (L k l : ℝ) else 0) * Ef K g u v k l := by
  have d0 := dT_nn L T
  have dK : ∀ e, dT L T e ≤ K e := fun e => by
    refine le_trans ?_ (NNReal.coe_le_coe.2 (hL e))
    push_cast
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    split_ifs <;> simp
  have dg : ∀ y, dT L T s(y, g) = 0 := fun y => sum_eq_zero fun u _ => sum_eq_zero fun v _ => by
    by_cases h : s(y, g) = s(u, v)
    · have : L u v = 0 := by
        by_contra q
        have := Lg u v q
        rcases Sym2.eq_iff.1 h with h | h
        · exact this.2 h.2.symm
        · exact this.1 h.2.symm
      simp [this]
    · simp [h]
  set k : Sym2 S → ℝ := fun e => K e
  set d : Sym2 S → ℝ := fun e => -dT L T e
  set H : S → ℝ := fun y => K s(y, g)
  have H0 : ∀ y, 0 ≤ H y := fun y => NNReal.coe_nonneg _
  have h := taylor (f := fun t => ∑ y, H y * co (ln k d t) (dl y + dl g)) (δ := δ) (c := ∑ u, ∑ v, (if u ∈ T then (L u v : ℝ) else 0) * ∑ k, ∑ l, (if k ∈ T then (L k l : ℝ) else 0) * Ef K g u v k l) δ0
    (fun t => HasDerivAt.fun_sum fun y _ => (co_d k d (dl y + dl g) t).const_mul (H y)) (fun t => HasDerivAt.fun_sum fun y _ => (c2_sum_d k d (dl y + dl g) t).const_mul (H y)) fun t ht => by
      rw [low_co d0 dK (ht.2.trans δ1)]
      set K' := low K (dT L T) t with hK'
      have Kl : ∀ e, K' e ≤ K e := low_le K d0 ht.1
      have KH : ∀ y, (K' s(y, g) : ℝ) = H y := fun y => by simp [hK', low, dg, H]
      have s1 : ∀ y e, d e * ∑ f, d f * c3 (fun e => (K' e : ℝ)) (dl y + dl g) (inc e) (inc f)
          = dT L T e * (fun A => ∑ k, ∑ l, (if k ∈ T then (L k l : ℝ) else 0) * c3 (fun e => (K' e : ℝ)) (dl y + dl g) A (dl k + dl l)) (inc e) := fun y e => by
        dsimp only
        rw [← sum_dT L T fun B => c3 (fun e => (K' e : ℝ)) (dl y + dl g) (inc e) B]
        simp only [d, neg_mul, sum_neg_distrib, mul_neg, neg_neg]
      have s2 : ∀ y, ∑ e, d e * ∑ f, d f * c3 (fun e => (K' e : ℝ)) (dl y + dl g) (inc e) (inc f)
          = ∑ u, ∑ v, (if u ∈ T then (L u v : ℝ) else 0) * ∑ k, ∑ l, (if k ∈ T then (L k l : ℝ) else 0) * c3 (fun e => (K' e : ℝ)) (dl y + dl g) (dl u + dl v) (dl k + dl l) := fun y => by
        rw [sum_congr rfl fun e _ => s1 y e]
        exact sum_dT L T fun A => ∑ k, ∑ l, (if k ∈ T then (L k l : ℝ) else 0) * c3 (fun e => (K' e : ℝ)) (dl y + dl g) A (dl k + dl l)
      simp only [s2]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun l _ => ?_
      by_cases a : L u v = 0
      · simp [a]
      by_cases b : L k l = 0
      · simp [b]
      have q := tri_sum K' g (Lg u v a).1 (Lg u v a).2 (Lg k l b).1 (Lg k l b).2
      simp only [KH] at q
      have q2 : Ef K' g u v k l ≤ Ef K g u v k l := by
        unfold Ef
        have m := fun A => rc_mono Kl A
        have m' := fun A => rz_mono g Kl A
        have n := fun A => rc_nn K A
        have n' := fun A => rc_nn K' A
        have w := fun A => rz_nn K' g A
        have pr : ∀ A B C, rc K' A * rc K' B * rz K' g C ≤ rc K A * rc K B * rz K g C := fun A B C =>
          mul_le_mul (mul_le_mul (m A) (m B) (n' B) (n A)) (m' C) (w C) (mul_nonneg (n A) (n B))
        linarith [pr (dl u + dl g) (dl l + dl g) (dl v + dl k), pr (dl u + dl g) (dl k + dl g) (dl v + dl l), pr (dl v + dl g) (dl l + dl g) (dl u + dl k), pr (dl v + dl g) (dl k + dl g) (dl u + dl l)]
      have c1 : (0:ℝ) ≤ if u ∈ T then (L u v : ℝ) else 0 := by split_ifs <;> simp
      have c2 : (0:ℝ) ≤ if k ∈ T then (L k l : ℝ) else 0 := by split_ifs <;> simp
      calc _ = (if u ∈ T then (L u v : ℝ) else 0) * ((if k ∈ T then (L k l : ℝ) else 0) * ∑ y, H y * c3 (fun e => (K' e : ℝ)) (dl y + dl g) (dl u + dl v) (dl k + dl l)) := by
            rw [mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (q.trans q2) c2) c1
  have l0 : ln k d 0 = k := by ext e; simp [ln]
  have sD : ∑ y, H y * ∑ e, d e * c2 k (dl y + dl g) (inc e) = -∑ u, ∑ v, (if u ∈ T then (L u v : ℝ) else 0) * Df K g u v := by
    rw [← sum_Df, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_neg, ← sum_neg_distrib]
    exact congrArg (H y * ·) (sum_congr rfl fun e _ => neg_mul _ _)
  have low1 : ∑ y, H y * (cT K T (dl y + dl g)).toReal ≤ ∑ y, H y * co (ln k d δ) (dl y + dl g) := by
    rw [low_co d0 dK δ1]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (H0 y)
    rw [co_rc, cT_Kof]
    refine rc_mono (fun e => ?_) _
    unfold Kof
    split_ifs with he
    · exact zero_le
    · have : dT L T e = 0 := sum_eq_zero fun u _ => sum_eq_zero fun v _ => by
        by_cases h1 : e = s(u, v)
        · have : u ∉ T := fun q => he (mem_touch.2 ⟨u, q, h1 ▸ Sym2.mem_mk_left _ _⟩)
          simp [this]
        · simp [h1]
      simp [low, this]
  rw [l0, sD] at h
  simp only [k, co_rc] at h low1 ⊢
  linarith

/-! ### The inequality -/

/-- `χ_u = ∑ H_x ⟨σ_x; σ_u⟩`. -/
noncomputable def chh (u : S) : ℝ := ∑ x, (K s(x, g) : ℝ) * rt K g x u

/-- `X_u = ∑ H_x ⟨σ_x σ_u⟩₀`. -/
noncomputable def Xz (u : S) : ℝ := ∑ x, (K s(x, g) : ℝ) * rz K g (dl x + dl u)

open Classical in
/-- One site in the cluster. -/
noncomputable def w1 (o x u : S) : ℝ≥0∞ := ep K (dl o + dl x) 0 fun n n' => (if con (pos univ (n + n')) o g then 0 else 1) * if con (pos univ (n + n')) o u then 1 else 0

open Classical in
/-- Two sites in the cluster. -/
noncomputable def w2 (o x u k : S) : ℝ≥0∞ := ep K (dl o + dl x) 0 fun n n' => (if con (pos univ (n + n')) o g then 0 else 1) * ((if con (pos univ (n + n')) o u then 1 else 0) * if con (pos univ (n + n')) o k then 1 else 0)

lemma w1_top (o x u : S) : w1 K g o x u ≠ ∞ := ep_top K fun _ _ => by split_ifs <;> simp
lemma w2_top (o x u k : S) : w2 K g o x u k ≠ ∞ := ep_top K fun _ _ => by split_ifs <;> simp

open Classical in
lemma w1_eq (o x u : S) : w1 K g o x u = ep K 0 0 fun n n' => if u ∈ cls {g} (n + n') then 0 else cT K (cls {g} (n + n')) (dl o + dl u) * cT K (cls {g} (n + n')) (dl x + dl u) := by
  have t := tog K o u (dl o + dl x) 0 fun m => if con (pos univ m) u g then 0 else 1
  have e : ∀ m : Sym2 S → ℕ, ((if con (pos univ m) o g then 0 else 1) * (if con (pos univ m) o u then 1 else 0) : ℝ≥0∞) = (if con (pos univ m) u g then 0 else 1) * if con (pos univ m) o u then 1 else 0 := fun m => by
    by_cases h : con (pos univ m) o u
    · have a : con (pos univ m) o g ↔ con (pos univ m) u g := ⟨fun q => (con_symm h).trans q, fun q => h.trans q⟩
      simp [h, a]
    · simp [h]
  unfold w1
  simp only [e]
  rw [t, show (dl o + dl x + (dl o + dl u) : S → ZMod 2) = dl x + dl u by
    have : (dl o + dl x + (dl o + dl u) : S → ZMod 2) = (dl o + dl o) + (dl x + dl u) := by abel
    rw [this, two, zero_add], zero_add, ep_comm K _ _ fun m => (if con (pos univ m) u g then 0 else 1) * if con (pos univ m) o u then 1 else 0]
  have gd : ∀ v : S, ∀ T ∈ ({T | u ∉ T} : Finset (Finset S)), Good T (dl v + dl u) := fun v T hT => good_pair (mem_filter.1 hT).2 v
  calc _ = ep K (dl o + dl u) (dl x + dl u) (fun n n' => if cls {g} (n + n') ∈ ({T | u ∉ T} : Finset (Finset S)) then 1 else 0) := by
        refine ep_congr K fun n n' h1 _ => ?_
        have c : con (pos univ (n + n')) o u := src_con h1
        rw [ite_eq_left c, mul_one]
        have : con (pos univ (n + n')) u g ↔ u ∈ cls {g} (n + n') := by
          simp only [mem_cls, mem_singleton, exists_eq_left]; exact ⟨con_symm, con_symm⟩
        by_cases h : u ∈ cls {g} (n + n') <;> simp [this, h]
    _ = _ := ep_dep K {g} _ (gd o) (gd x) fun _ => 1
    _ = _ := by
        refine ep_congr K fun n n' _ _ => ?_
        by_cases h : u ∈ cls {g} (n + n') <;> simp [h]

/-- Cauchy–Schwarz. -/
lemma ep_sq (Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞) (h : ep K 0 0 Ψ ≠ ∞) : ep K 0 0 Ψ * ep K 0 0 Ψ ≤ ep K 0 0 fun n n' => Ψ n n' * Ψ n n' := by
  obtain ⟨c, hc⟩ : ∃ c, c = ep K 0 0 Ψ := ⟨_, rfl⟩
  rw [← hc] at h ⊢
  have a : ∀ x : ℝ≥0∞, c * x + c * x ≤ x * x + c * c := fun x => by
    by_cases hx : x = ∞
    · subst hx; simp
    lift x to ℝ≥0 using hx
    clear hc
    lift c to ℝ≥0 using h
    have : c * x + c * x ≤ x * x + c * c := by
      rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((c:ℝ) - x)]
    exact_mod_cast this
  have q := ep_mono K (A := 0) (C := 0) (Ψ := fun n n' => c * Ψ n n' + c * Ψ n n') (Ψ' := fun n n' => Ψ n n' * Ψ n n' + c * c) fun n n' _ _ => a _
  rw [ep_add, ep_add, ep_mulc, ← hc, show ep K 0 0 (fun _ _ => c * c) = c * c by
    have := ep_mulc K 0 0 (c * c) fun _ _ => 1
    simp only [mul_one] at this
    rw [this, ep_prob, mul_one]] at q
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top h h)).1 q

open Classical in
lemma chh_sq (u : S) : chh K g u ^ 2 ≤ ∑ o, ∑ x, (K s(o, g) : ℝ) * (K s(x, g) : ℝ) * (w1 K g o x u).toReal := by
  set Ψ : (Sym2 S → ℕ) → (Sym2 S → ℕ) → ℝ≥0∞ := fun n n' => ∑ x, (K s(x, g) : ℝ≥0∞) * if u ∈ cls {g} (n + n') then 0 else cT K (cls {g} (n + n')) (dl x + dl u)
  have e1 : ep K 0 0 Ψ = ∑ x, (K s(x, g) : ℝ≥0∞) * tr K g x u := by
    simp only [Ψ]
    rw [ep_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ep_mulc]
    congr 1
    rw [tr_comm, tr_dep]
    simp only [← cl_eq_cls, add_comm (dl u) (dl x)]
  have t : ep K 0 0 Ψ ≠ ∞ := by
    rw [e1]; exact ENNReal.sum_ne_top.2 fun x _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (tr_top K g x u)
  have e2 : ep K 0 0 (fun n n' => Ψ n n' * Ψ n n') = ∑ o, ∑ x, (K s(o, g) : ℝ≥0∞) * (K s(x, g) : ℝ≥0∞) * w1 K g o x u := by
    simp only [Ψ, sum_mul_sum]
    rw [ep_sum]
    refine sum_congr rfl fun o _ => ?_
    rw [ep_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [w1_eq, ← ep_mulc]
    refine ep_congr K fun n n' _ _ => ?_
    split_ifs
    · simp
    · ring
  have h := ep_sq K Ψ t
  rw [e1, e2] at h
  have ft : ∀ o x, (K s(o, g) : ℝ≥0∞) * (K s(x, g) : ℝ≥0∞) * w1 K g o x u ≠ ∞ := fun o x => ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (w1_top K g o x u)
  have h' := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun o _ => ENNReal.sum_ne_top.2 fun x _ => ft o x) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (tr_top K g x u), ENNReal.toReal_sum fun o _ => ENNReal.sum_ne_top.2 fun x _ => ft o x] at h'
  simp only [ENNReal.toReal_sum fun x _ => ft _ x, ENNReal.toReal_mul, ENNReal.coe_toReal] at h'
  rw [sq]; exact h'

lemma Xz_nn (u : S) : 0 ≤ Xz K g u := sum_nonneg fun _ _ => mul_nonneg (NNReal.coe_nonneg _) (rz_nn K g _)

lemma w2_sum (u k : S) : ∑ o, ∑ x, (K s(o, g) : ℝ) * (K s(x, g) : ℝ) * (w2 K g o x u k).toReal ≤ 2 * (rz K g (dl u + dl k) * Xz K g u * Xz K g k) := by
  have b : ∀ o x, (w2 K g o x u k).toReal ≤ rz K g (dl u + dl k) * (rz K g (dl o + dl k) * rz K g (dl x + dl u) + rz K g (dl o + dl u) * rz K g (dl x + dl k)) := fun o x => by
    have h := two_vis K g o x u k
    have z := G0_top K g
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (z _) (z _)) (z _), ENNReal.mul_ne_top (z _) (ENNReal.mul_ne_top (z _) (z _))⟩) h
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.mul_ne_top (z _) (z _)) (z _)) (ENNReal.mul_ne_top (z _) (ENNReal.mul_ne_top (z _) (z _)))] at h'
    simp only [ENNReal.toReal_mul] at h'
    refine h'.trans (le_of_eq ?_)
    unfold rz
    rw [add_comm (dl k) (dl u), add_comm (dl u) (dl x), add_comm (dl k) (dl x)]
    ring
  calc _ ≤ ∑ o, ∑ x, (K s(o, g) : ℝ) * (K s(x, g) : ℝ) * (rz K g (dl u + dl k) * (rz K g (dl o + dl k) * rz K g (dl x + dl u) + rz K g (dl o + dl u) * rz K g (dl x + dl k))) :=
        sum_le_sum fun o _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (b o x) (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
    _ = rz K g (dl u + dl k) * (Xz K g k * Xz K g u + Xz K g u * Xz K g k) := by
        unfold Xz
        rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun o _ => ?_
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ = _ := by ring

variable {K g L} in
/-- The sum of `bet` over `y`. -/
lemma bet_sum (hL : ∀ e, (∑ u, ∑ v, if e = s(u, v) then L u v else 0) ≤ K e) (Lg : ∀ u v, L u v ≠ 0 → u ≠ g ∧ v ≠ g) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (o x : S) :
    ∑ y, (K s(y, g) : ℝ) * (bet K g o x y).toReal + δ * ∑ u, ∑ v, (L u v : ℝ) * Df K g u v * (w1 K g o x u).toReal
      ≤ ∑ y, (K s(y, g) : ℝ) * (rt K g o x * rc K (dl y + dl g))
        + δ ^ 2 / 2 * ∑ u, ∑ v, ∑ k, ∑ l, (L u v : ℝ) * (L k l : ℝ) * Ef K g u v k l * (w2 K g o x u k).toReal := by
  classical
  -- everything as expectations of nonnegative functions
  obtain ⟨D, hD⟩ : ∃ D : S → S → ℝ≥0, ∀ u v, (D u v : ℝ) = Df K g u v := ⟨fun u v => ⟨_, Df_nn K g u v⟩, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : S → S → S → S → ℝ≥0, ∀ u v k l, (E u v k l : ℝ) = Ef K g u v k l := ⟨fun u v k l => ⟨_, Ef_nn K g u v k l⟩, fun _ _ _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : S → ℝ≥0, ∀ y, (M y : ℝ) = rc K (dl y + dl g) := ⟨fun y => ⟨_, rc_nn K _⟩, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, (d : ℝ) = δ := ⟨⟨δ, δ0⟩, rfl⟩
  have pt : ∀ T : Finset S, ∑ y, (K s(y, g) : ℝ≥0∞) * cT K T (dl y + dl g) + (d : ℝ≥0∞) * ∑ u, ∑ v, (L u v : ℝ≥0∞) * D u v * (if u ∈ T then 1 else 0)
      ≤ ∑ y, (K s(y, g) : ℝ≥0∞) * M y + ((d ^ 2 / 2 : ℝ≥0) : ℝ≥0∞) * ∑ u, ∑ v, ∑ k, ∑ l, (L u v : ℝ≥0∞) * L k l * E u v k l * ((if u ∈ T then 1 else 0) * if k ∈ T then 1 else 0) := fun T => by
    have h := clus_le hL Lg δ0 δ1 T
    obtain ⟨c, hc⟩ : ∃ c : S → ℝ≥0, ∀ y, cT K T (dl y + dl g) = c y := ⟨fun y => (cT K T (dl y + dl g)).toNNReal, fun y => (ENNReal.coe_toNNReal (ne_top_of_le_ne_top (cr_top K _) (cT_le K T _))).symm⟩
    simp only [hc, ENNReal.coe_toReal, ← hD, ← hE, ← hM, ← hd] at h
    simp only [hc]
    have h' : ∑ y, K s(y, g) * c y + d * ∑ u, ∑ v, L u v * D u v * (if u ∈ T then 1 else 0)
        ≤ ∑ y, K s(y, g) * M y + d ^ 2 / 2 * ∑ u, ∑ v, ∑ k, ∑ l, L u v * L k l * E u v k l * ((if u ∈ T then 1 else 0) * if k ∈ T then 1 else 0) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · congr 2
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        split_ifs <;> simp
      · congr 2
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        split_ifs <;> simp [mul_assoc]
    have h2 := ENNReal.coe_le_coe.2 h'
    push_cast at h2 ⊢
    simp only [apply_ite ((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.coe_one, ENNReal.coe_zero] at h2
    exact h2
  have big : ∑ y, (K s(y, g) : ℝ≥0∞) * bet K g o x y + (d : ℝ≥0∞) * ∑ u, ∑ v, (L u v : ℝ≥0∞) * D u v * w1 K g o x u
      ≤ ∑ y, (K s(y, g) : ℝ≥0∞) * (M y * tr K g o x) + ((d ^ 2 / 2 : ℝ≥0) : ℝ≥0∞) * ∑ u, ∑ v, ∑ k, ∑ l, (L u v : ℝ≥0∞) * L k l * E u v k l * w2 K g o x u k := by
    unfold bet w1 w2 tr
    simp only [← ep_mulc, ← ep_sum, ← ep_add]
    refine ep_mono K fun n n' _ _ => ?_
    by_cases h : g ∈ cl o (n + n')
    · have h1 := mem_cl.1 h
      simp [h, h1]
    · have h1 : ¬ con (pos univ (n + n')) o g := fun q => h (mem_cl.2 q)
      have p := pt (cl o (n + n'))
      simp only [mem_cl] at p
      simp only [h, h1, ite_false, one_mul, mul_one]
      exact p
  have tw1 := w1_top K g o x
  have tw2 := w2_top K g o x
  obtain ⟨a, ha⟩ : ∃ a : S → ℝ≥0, ∀ u, w1 K g o x u = a u := ⟨fun u => (w1 K g o x u).toNNReal, fun u => (ENNReal.coe_toNNReal (tw1 u)).symm⟩
  obtain ⟨b, hb⟩ : ∃ a : S → S → ℝ≥0, ∀ u k, w2 K g o x u k = a u k := ⟨fun u k => (w2 K g o x u k).toNNReal, fun u k => (ENNReal.coe_toNNReal (tw2 u k)).symm⟩
  obtain ⟨c, hc⟩ : ∃ a : S → ℝ≥0, ∀ u, bet K g o x u = a u := ⟨fun u => (bet K g o x u).toNNReal, fun u => (ENNReal.coe_toNNReal (bet_top K g o x u)).symm⟩
  obtain ⟨t, ht⟩ : ∃ a : ℝ≥0, tr K g o x = a := ⟨(tr K g o x).toNNReal, (ENNReal.coe_toNNReal (tr_top K g o x)).symm⟩
  unfold rt
  simp only [ha, hb, hc, ht] at big
  simp only [ha, hb, hc, ht, ENNReal.coe_toReal, ← hD, ← hE, ← hM, ← hd]
  have big' : ∑ y, K s(y, g) * c y + d * ∑ u, ∑ v, L u v * D u v * a u ≤ ∑ y, K s(y, g) * (M y * t) + d ^ 2 / 2 * ∑ u, ∑ v, ∑ k, ∑ l, L u v * L k l * E u v k l * b u k := by
    rw [← ENNReal.coe_le_coe]; push_cast at big ⊢; exact big
  have q := NNReal.coe_le_coe.2 big'
  push_cast at q
  simp only [mul_comm (t : ℝ)]
  exact q

omit [DecidableEq S] in
/-- The summation in `field_ineq`. -/
lemma field_alg {H : S → ℝ} (H0 : ∀ y, 0 ≤ H y) {C b : S → S → S → ℝ} {F : S → S → ℝ} {E : S → S → S → S → ℝ} {p : S → S → S → ℝ} {q : S → S → S → S → ℝ} {c : S → ℝ} {r : S → S → ℝ} {δ : ℝ} (δ0 : 0 ≤ δ)
    (hF : ∀ u v, 0 ≤ F u v) (hE : ∀ u v k l, 0 ≤ E u v k l)
    (h1 : ∀ o x y, C o x y ≤ b o x y + b o y x)
    (h2 : ∀ o x, ∑ y, H y * b o x y ≤ δ ^ 2 / 2 * (∑ u, ∑ v, ∑ k, ∑ l, E u v k l * q o x u k) - δ * ∑ u, ∑ v, F u v * p o x u)
    (h3 : ∀ u, c u ^ 2 ≤ ∑ o, ∑ x, H o * H x * p o x u) (h4 : ∀ u k, ∑ o, ∑ x, H o * H x * q o x u k ≤ 2 * r u k) :
    ∑ o, ∑ x, ∑ y, H o * H x * H y * C o x y + 2 * δ * ∑ u, ∑ v, F u v * c u ^ 2 ≤ 2 * δ ^ 2 * ∑ u, ∑ v, ∑ k, ∑ l, E u v k l * r u k := by
  have s1 : ∑ o, ∑ x, ∑ y, H o * H x * H y * C o x y ≤ 2 * ∑ o, ∑ x, H o * H x * ∑ y, H y * b o x y := by
    calc _ ≤ ∑ o, ∑ x, ∑ y, H o * H x * H y * (b o x y + b o y x) := sum_le_sum fun o _ => sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (h1 o x y) (mul_nonneg (mul_nonneg (H0 _) (H0 _)) (H0 _))
      _ = ∑ o, (∑ x, ∑ y, H o * H x * H y * b o x y + ∑ x, ∑ y, H o * H x * H y * b o y x) := by
          simp only [mul_add, sum_add_distrib]
      _ = ∑ o, (∑ x, ∑ y, H o * H x * H y * b o x y + ∑ x, ∑ y, H o * H x * H y * b o x y) := by
          refine sum_congr rfl fun o _ => ?_
          congr 1
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      _ = _ := by
          simp only [← two_mul, ← mul_sum]
          congr 1
          refine sum_congr rfl fun o _ => sum_congr rfl fun x _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have s3 : ∑ o, ∑ x, H o * H x * ∑ y, H y * b o x y ≤ δ ^ 2 / 2 * (∑ o, ∑ x, H o * H x * ∑ u, ∑ v, ∑ k, ∑ l, E u v k l * q o x u k) - δ * ∑ o, ∑ x, H o * H x * ∑ u, ∑ v, F u v * p o x u := by
    calc _ ≤ ∑ o, ∑ x, H o * H x * _ := sum_le_sum fun o _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h2 o x) (mul_nonneg (H0 _) (H0 _))
      _ = ∑ o, ∑ x, (δ ^ 2 / 2 * (H o * H x * ∑ u, ∑ v, ∑ k, ∑ l, E u v k l * q o x u k) - δ * (H o * H x * ∑ u, ∑ v, F u v * p o x u)) :=
          sum_congr rfl fun o _ => sum_congr rfl fun x _ => by ring
      _ = _ := by simp only [sum_sub_distrib, ← mul_sum]
  have s4 : ∑ u, ∑ v, F u v * c u ^ 2 ≤ ∑ o, ∑ x, H o * H x * ∑ u, ∑ v, F u v * p o x u := by
    calc _ ≤ ∑ u, ∑ v, F u v * ∑ o, ∑ x, H o * H x * p o x u := sum_le_sum fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h3 u) (hF u v)
      _ = _ := by
          simp only [← Fintype.sum_prod_type', mul_sum]
          exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring
  have s5 : ∑ o, ∑ x, H o * H x * ∑ u, ∑ v, ∑ k, ∑ l, E u v k l * q o x u k ≤ 2 * ∑ u, ∑ v, ∑ k, ∑ l, E u v k l * r u k := by
    calc _ = ∑ u, ∑ v, ∑ k, ∑ l, E u v k l * ∑ o, ∑ x, H o * H x * q o x u k := by
          simp only [← Fintype.sum_prod_type', mul_sum]
          exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.1, x.2.1), fun x => (x.2.2.2.2.1, x.2.2.2.2.2, x.1, x.2.1, x.2.2.1, x.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring
      _ ≤ ∑ u, ∑ v, ∑ k, ∑ l, E u v k l * (2 * r u k) :=
          sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun k _ => sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h4 u k) (hE u v k l)
      _ = _ := by
          simp only [mul_sum]
          exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have a1 := mul_le_mul_of_nonneg_left s4 δ0
  have a2 := mul_le_mul_of_nonneg_left s5 (by positivity : 0 ≤ δ ^ 2 / 2)
  linarith

variable {K g L} in
/-- **The lower bound for the curvature of the magnetization.** -/
theorem field_ineq (hL : ∀ e, (∑ u, ∑ v, if e = s(u, v) then L u v else 0) ≤ K e) (Lg : ∀ u v, L u v ≠ 0 → u ≠ g ∧ v ≠ g) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) :
    ∑ o, ∑ x, ∑ y, (K s(o, g) : ℝ) * (K s(x, g) : ℝ) * (K s(y, g) : ℝ) * c3 (fun e => (K e : ℝ)) (dl o + dl g) (dl x + dl g) (dl y + dl g)
      + 2 * δ * ∑ u, ∑ v, (L u v : ℝ) * Df K g u v * chh K g u ^ 2
      ≤ 2 * δ ^ 2 * ∑ u, ∑ v, ∑ k, ∑ l, (L u v : ℝ) * (L k l : ℝ) * Ef K g u v k l * (rz K g (dl u + dl k) * Xz K g u * Xz K g k) :=
  field_alg (H := fun y => (K s(y, g) : ℝ)) (fun y => NNReal.coe_nonneg _) (b := fun o x y => (bet K g o x y).toReal - rt K g o x * rc K (dl y + dl g)) δ0
    (fun u v => mul_nonneg (NNReal.coe_nonneg _) (Df_nn K g u v)) (fun u v k l => mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (Ef_nn K g u v k l))
    (three_le K g) (fun o x => by
      have := bet_sum hL Lg δ0 δ1 o x
      simp only [mul_sub, sum_sub_distrib]
      linarith) (chh_sq K g) (w2_sum K g)

end weak

end DSTriviality.Current
