import DSTriviality.Griffiths4

/-!
# Reflection positivity

`∑ c_a c_b ⟨φ_{x_a} φ_{θ x_b}⟩ ≥ 0` for a reflection `θ` and points `x_a` on one side of the plane or on it, when the only couplings across the plane are
`K(x, θx) ≥ 0`.  `rp_finite` is the statement in a finite system, `rp_inf` in infinite volume.  The single-site law is arbitrary.
-/

open MeasureTheory Filter Topology Real Finset

set_option linter.unusedSectionVars false

namespace DSTriviality.Spin

open PhiFour
open scoped ENNReal NNReal

section fin
variable {A F : Type*} [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F] {ρ : Measure ℝ}

/-- The spins on the two sides and on the plane. -/
def lf (φ : (A ⊕ A) ⊕ F → ℝ) (x : A) : ℝ := φ (.inl (.inl x))
def rt (φ : (A ⊕ A) ⊕ F → ℝ) (x : A) : ℝ := φ (.inl (.inr x))
def md (φ : (A ⊕ A) ⊕ F → ℝ) (x : F) : ℝ := φ (.inr x)

/-- Given the spins on the plane the two sides are independent. -/
lemma fub [IsFiniteMeasure ρ] (u : (A → ℝ) → (F → ℝ) → ℝ) : 0 ≤ ∫ φ, u (lf φ) (md φ) * u (rt φ) (md φ) ∂free ((A ⊕ A) ⊕ F) ρ := by
  have m2 := (measurePreserving_sumPiEquivProdPi (fun _ : (A ⊕ A) ⊕ F => ρ)).symm
  have m1 := (measurePreserving_sumPiEquivProdPi (fun _ : A ⊕ A => ρ)).symm
  unfold free
  rw [← m2.integral_comp']
  by_cases h : Integrable (fun p : ((A ⊕ A) → ℝ) × (F → ℝ) => u (fun x => p.1 (.inl x)) p.2 * u (fun x => p.1 (.inr x)) p.2)
      ((Measure.pi fun _ : A ⊕ A => ρ).prod (Measure.pi fun _ : F => ρ))
  · refine le_of_le_of_eq ?_ (integral_prod_symm _ h).symm
    refine integral_nonneg fun f => ?_
    dsimp only
    rw [← m1.integral_comp']
    have := integral_prod_mul (μ := Measure.pi fun _ : A => ρ) (ν := Measure.pi fun _ : A => ρ) (fun a => u a f) fun a => u a f
    refine le_of_le_of_eq (mul_self_nonneg (∫ a, u a f ∂Measure.pi fun _ : A => ρ)) this.symm
  · exact (integral_undef h).ge

/-- Half of the energy. -/
noncomputable def hP (J : Matrix ((A ⊕ A) ⊕ F) ((A ⊕ A) ⊕ F) ℝ) (a : A → ℝ) (f : F → ℝ) : ℝ :=
  1 / 2 * ∑ x, ∑ y, J (.inl (.inl x)) (.inl (.inl y)) * a x * a y + ∑ x, ∑ y, J (.inl (.inl x)) (.inr y) * a x * f y + 1 / 4 * ∑ x, ∑ y, J (.inr x) (.inr y) * f x * f y

/-- Couplings that are symmetric, invariant under the reflection, and zero across the plane except between mirror images. -/
structure RefJ (J : Matrix ((A ⊕ A) ⊕ F) ((A ⊕ A) ⊕ F) ℝ) : Prop where
  symm : ∀ x y, J x y = J y x
  same : ∀ x y, J (.inl (.inr x)) (.inl (.inr y)) = J (.inl (.inl x)) (.inl (.inl y))
  mid : ∀ x y, J (.inl (.inr x)) (.inr y) = J (.inl (.inl x)) (.inr y)
  off : ∀ x y, x ≠ y → J (.inl (.inl x)) (.inl (.inr y)) = 0
  pos : ∀ x, 0 ≤ J (.inl (.inl x)) (.inl (.inr x))

variable {J : Matrix ((A ⊕ A) ⊕ F) ((A ⊕ A) ⊕ F) ℝ}

lemma pair_half (R : RefJ J) (φ : (A ⊕ A) ⊕ F → ℝ) :
    pair J φ = hP J (lf φ) (md φ) + hP J (rt φ) (md φ) + ∑ x, J (.inl (.inl x)) (.inl (.inr x)) * lf φ x * rt φ x := by
  have c1 : ∑ x, ∑ y, J (.inl (.inl x)) (.inl (.inr y)) * φ (.inl (.inl x)) * φ (.inl (.inr y)) = ∑ x, J (.inl (.inl x)) (.inl (.inr x)) * φ (.inl (.inl x)) * φ (.inl (.inr x)) :=
    sum_congr rfl fun x _ => sum_eq_single x (fun y _ h => by rw [R.off x y (Ne.symm h)]; ring) (by simp)
  have c2 : ∑ x, ∑ y, J (.inl (.inr x)) (.inl (.inl y)) * φ (.inl (.inr x)) * φ (.inl (.inl y)) = ∑ x, J (.inl (.inl x)) (.inl (.inr x)) * φ (.inl (.inl x)) * φ (.inl (.inr x)) := by
    rw [sum_comm, ← c1]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [R.symm]; ring
  have c3 : ∑ x, ∑ y, J (.inr x) (.inl (.inl y)) * φ (.inr x) * φ (.inl (.inl y)) = ∑ x, ∑ y, J (.inl (.inl x)) (.inr y) * φ (.inl (.inl x)) * φ (.inr y) := by
    rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [R.symm]; ring
  have c4 : ∑ x, ∑ y, J (.inr x) (.inl (.inr y)) * φ (.inr x) * φ (.inl (.inr y)) = ∑ x, ∑ y, J (.inl (.inl x)) (.inr y) * φ (.inl (.inr x)) * φ (.inr y) := by
    rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [R.symm, R.mid]; ring
  unfold pair hP lf rt md
  simp only [Fintype.sum_sum_type, sum_add_distrib, R.same, R.mid, c1, c2, c3, c4]
  ring

/-- **Reflection positivity** in a finite system. -/
theorem rp_finite (hρ : Law ρ) (R : RefJ J) (c : A → ℝ) (d : F → ℝ) :
    0 ≤ ev ρ J fun φ => (∑ x, c x * lf φ x + ∑ y, d y * md φ y) * (∑ x, c x * rt φ x + ∑ y, d y * md φ y) := by
  have := hρ.fin
  refine div_nonneg ?_ (Z_pos hρ J).le
  set k : A → ℝ := fun x => J (.inl (.inl x)) (.inl (.inr x)) with hk
  set t : ((A ⊕ A) ⊕ F → ℝ) → ℝ := fun φ => ∑ x, k x * lf φ x * rt φ x with ht
  set g : (A → ℝ) → (F → ℝ) → ℝ := fun a f => ∑ x, c x * a x + ∑ y, d y * f y with hg
  set u : (A → ℝ) → (F → ℝ) → ℝ := fun a f => g a f * exp (hP J a f) with hu
  have N := nsq_nonneg (ι := (A ⊕ A) ⊕ F)
  have mt : Measurable t := by unfold t lf rt; fun_prop
  have bt : ∀ φ, |t φ| ≤ (∑ x, |k x|) * nsq φ := fun φ => by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_assoc, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := sq_le_nsq φ (.inl (.inl x))
    have h2 := sq_le_nsq φ (.inl (.inr x))
    change |φ (.inl (.inl x)) * φ (.inl (.inr x))| ≤ _
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (φ (.inl (.inl x)) + φ (.inl (.inr x))), sq_nonneg (φ (.inl (.inl x)) - φ (.inl (.inr x)))]
  have K0 : 0 ≤ ∑ x, |k x| := sum_nonneg fun _ _ => abs_nonneg _
  have uu : ∀ φ, u (lf φ) (md φ) * u (rt φ) (md φ) = g (lf φ) (md φ) * g (rt φ) (md φ) * (exp (pair J φ) * exp (-t φ)) := fun φ => by
    rw [← exp_add, pair_half R φ, show ∀ a b c : ℝ, a + b + c + -c = a + b from fun a b c => by ring, exp_add]; simp only [hu]; ring
  have Tu : Tm nsq fun φ : (A ⊕ A) ⊕ F → ℝ => u (lf φ) (md φ) * u (rt φ) (md φ) := by
    simp only [uu]
    have T1 : Tm nsq fun φ : (A ⊕ A) ⊕ F → ℝ => g (lf φ) (md φ) :=
      Tm.add N (Tm.sum N _ fun x => (Tm.const _).mul (tm_coord _)) (Tm.sum N _ fun x => (Tm.const _).mul (tm_coord _))
    have T2 : Tm nsq fun φ : (A ⊕ A) ⊕ F → ℝ => g (rt φ) (md φ) :=
      Tm.add N (Tm.sum N _ fun x => (Tm.const _).mul (tm_coord _)) (Tm.sum N _ fun x => (Tm.const _).mul (tm_coord _))
    exact (T1.mul T2).mul ((tm_exp J).mul (Tm.exp mt.neg K0 fun φ => (neg_le_abs _).trans (bt φ)))
  -- one term of the exponential series
  have term : ∀ n : ℕ, 0 ≤ ∫ φ, u (lf φ) (md φ) * u (rt φ) (md φ) * (t φ ^ n / n.factorial) ∂free _ ρ := fun n => by
    have e : ∀ φ, u (lf φ) (md φ) * u (rt φ) (md φ) * (t φ ^ n / n.factorial)
        = ∑ p : Fin n → A, ((∏ i, k (p i)) / n.factorial) * ((u (lf φ) (md φ) * ∏ i, lf φ (p i)) * (u (rt φ) (md φ) * ∏ i, rt φ (p i))) := fun φ => by
      have : t φ ^ n = ∑ p : Fin n → A, ∏ i, (k (p i) * lf φ (p i) * rt φ (p i)) := by
        rw [ht, Fintype.sum_pow]
      rw [this, sum_div, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [prod_mul_distrib, prod_mul_distrib]; ring
    simp only [e]
    have Ti : ∀ p : Fin n → A, Tm nsq fun φ : (A ⊕ A) ⊕ F → ℝ => ((∏ i, k (p i)) / n.factorial) * ((u (lf φ) (md φ) * ∏ i, lf φ (p i)) * (u (rt φ) (md φ) * ∏ i, rt φ (p i))) := fun p => by
      have := (Tm.const (N := nsq) ((∏ i, k (p i)) / n.factorial)).mul (Tu.mul ((Tm.prod univ fun i => tm_coord (.inl (.inl (p i)))).mul (Tm.prod univ fun i => tm_coord (.inl (.inr (p i))))))
      refine (congrArg (Tm nsq) (funext fun φ => ?_)).mp this
      change _ * (_ * ((∏ i, lf φ (p i)) * ∏ i, rt φ (p i))) = _
      ring
    rw [integral_finsetSum _ fun p _ => Tm.int (nsq_int hρ) (Ti p)]
    refine sum_nonneg fun p _ => ?_
    rw [integral_const_mul]
    exact mul_nonneg (div_nonneg (prod_nonneg fun i _ => R.pos _) (Nat.cast_nonneg _)) (fub fun a f => u a f * ∏ i, a (p i))
  have Ta : Tm nsq fun φ : (A ⊕ A) ⊕ F → ℝ => |u (lf φ) (md φ) * u (rt φ) (md φ)| * exp |t φ| := (Tu.abs).mul (Tm.exp mt.norm K0 bt)
  have L : Tendsto (fun M : ℕ => ∫ φ, u (lf φ) (md φ) * u (rt φ) (md φ) * ∑ n ∈ range M, t φ ^ n / n.factorial ∂free _ ρ) atTop
      (𝓝 (∫ φ, u (lf φ) (md φ) * u (rt φ) (md φ) * exp (t φ) ∂free _ ρ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun M => ?_) (Tm.int (nsq_int hρ) Ta) (fun M => ae_of_all _ fun φ => ?_) (ae_of_all _ fun φ => ?_)
    · exact (Tu.1.mul (measurable_fun_sum _ fun n _ => (mt.pow_const n).div_const _)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      simp only [abs_div, abs_pow, Nat.abs_cast]
      exact sum_le_exp_of_nonneg (abs_nonneg _) M
    · refine Tendsto.const_mul _ ?_
      have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t φ)).tendsto_sum_nat
      rwa [← Real.exp_eq_exp_ℝ] at this
  have pos := ge_of_tendsto' L fun M => by
    simp only [mul_sum]
    rw [integral_finsetSum _ fun n _ => Tm.int (nsq_int hρ) (Tu.mul (?_ : Tm nsq fun φ => t φ ^ n / n.factorial))]
    · exact sum_nonneg fun n _ => term n
    · have Tt : Tm nsq t := Tm.sum N _ fun x => ((Tm.const _).mul (tm_coord _)).mul (tm_coord _)
      simpa only [div_eq_mul_inv] using (Tt.pow n).mul (Tm.const _)
  refine pos.trans_eq (integral_congr_ae (ae_of_all _ fun φ => ?_))
  dsimp only
  rw [uu, mul_assoc, mul_assoc (exp _), ← exp_add, neg_add_cancel, exp_zero, mul_one]

end fin

/-! ### The lattice -/

section inf
variable {d : ℕ} {ρ : Measure ℝ} {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {θ : (Fin d → ℤ) → (Fin d → ℤ)} {N : (Fin d → ℤ) → Prop}

/-- What is used about a reflection of the lattice. -/
structure Mirror (K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (θ : (Fin d → ℤ) → (Fin d → ℤ)) (N : (Fin d → ℤ) → Prop) : Prop where
  inv : ∀ x, θ (θ x) = x
  dis : ∀ x, N x → ¬ N (θ x)
  fix : ∀ x, ¬ N x → ¬ N (θ x) → θ x = x
  nonneg : ∀ x y, 0 ≤ K x y
  symm : ∀ x y, K x y = K y x
  Ki : ∀ x y, K (θ x) (θ y) = K x y
  cross : ∀ x y, N x → N y → x ≠ y → K x (θ y) = 0

/-- Reflection positivity in a finite symmetric set. -/
theorem rp_vol (hρ : Law ρ) (M : Mirror K θ N) {V : Finset (Fin d → ℤ)} (hV : ∀ x ∈ V, θ x ∈ V) {ι : Type*} [Fintype ι] (x : ι → Fin d → ℤ)
    (xV : ∀ a, x a ∈ V) (hx : ∀ a, N (x a) ∨ θ (x a) = x a) (c : ι → ℝ) : 0 ≤ ∑ a, ∑ b, c a * c b * gV ρ K V (x a) (θ (x b)) := by
  classical
  let A := {v : V // N v}
  let F := {v : V // ¬ N v ∧ θ v = v}
  let f : (A ⊕ A) ⊕ F → V := Sum.elim (Sum.elim (fun a => a.1) fun a => ⟨θ a.1, hV _ a.1.2⟩) fun a => a.1
  have inj : Function.Injective f := by
    rintro ((a | a) | a) ((b | b) | b) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · rw [Subtype.ext h]
    · have h' : (a.1 : Fin d → ℤ) = θ b.1 := congrArg Subtype.val h
      exact absurd a.2 (h' ▸ M.dis _ b.2)
    · exact absurd a.2 (h ▸ b.2.1)
    · have h' : θ a.1 = (b.1 : Fin d → ℤ) := congrArg Subtype.val h
      exact absurd b.2 (h' ▸ M.dis _ a.2)
    · have h' : θ a.1 = θ b.1 := congrArg Subtype.val h
      have : (a.1 : Fin d → ℤ) = b.1 := by rw [← M.inv a.1, h', M.inv]
      rw [Subtype.ext (Subtype.ext this)]
    · have h' : θ a.1 = (b.1 : Fin d → ℤ) := congrArg Subtype.val h
      have : (a.1 : Fin d → ℤ) = b.1 := by rw [← M.inv a.1, h', b.2.2]
      exact absurd a.2 (this ▸ b.2.1)
    · exact absurd b.2 (h ▸ a.2.1)
    · have h' : (a.1 : Fin d → ℤ) = θ b.1 := congrArg Subtype.val h
      have : (b.1 : Fin d → ℤ) = a.1 := by rw [← M.inv b.1, ← h', a.2.2]
      exact absurd b.2 (this ▸ a.2.1)
    · rw [Subtype.ext h]
  have sur : Function.Surjective f := fun v => by
    by_cases h : N v
    · exact ⟨.inl (.inl ⟨v, h⟩), rfl⟩
    · by_cases k : N (θ v)
      · exact ⟨.inl (.inr ⟨⟨θ v, hV _ v.2⟩, k⟩), Subtype.ext (M.inv v)⟩
      · exact ⟨.inr ⟨v, h, M.fix _ h k⟩, rfl⟩
  let e : (A ⊕ A) ⊕ F ≃ V := Equiv.ofBijective f ⟨inj, sur⟩
  have R : RefJ (fun p q => K (e p) (e q)) := by
    refine ⟨fun p q => M.symm _ _, fun a b => M.Ki _ _, fun a b => ?_, fun a b h => ?_, fun a => M.nonneg _ _⟩
    · change K (θ a.1) b.1 = K a.1 b.1
      conv_lhs => rw [← b.2.2]
      exact M.Ki _ _
    · exact M.cross _ _ a.2 b.2 fun k => h (Subtype.ext (Subtype.ext k))
  -- the coefficients
  set c1 : A → ℝ := fun v => ∑ a, if x a = v.1 then c a else 0 with hc1
  set c2 : F → ℝ := fun v => ∑ a, if x a = v.1 then c a else 0 with hc2
  have key := rp_finite hρ R c1 c2
  have obs : ∀ φ : V → ℝ, (∑ v, c1 v * lf (fun p => φ (e p)) v + ∑ v, c2 v * md (fun p => φ (e p)) v) = ∑ a, c a * φ ⟨x a, xV a⟩ := fun φ => by
    simp only [hc1, hc2, sum_mul]
    rw [sum_comm, sum_comm (s := (univ : Finset F)), ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : N (x a)
    · rw [sum_eq_single (⟨⟨x a, xV a⟩, h⟩ : A) (fun b _ hb => ?_) (by simp), sum_eq_zero fun b _ => ?_, add_zero, ite_eq_left rfl]
      · rfl
      · rw [ite_eq_right, zero_mul]; exact fun k => b.2.1 (k ▸ h)
      · rw [ite_eq_right, zero_mul]; exact fun k => hb (Subtype.ext (Subtype.ext k.symm))
    · have g := (hx a).resolve_left h
      rw [sum_eq_zero fun b _ => ?_, sum_eq_single (⟨⟨x a, xV a⟩, h, g⟩ : F) (fun b _ hb => ?_) (by simp), zero_add, ite_eq_left rfl]
      · rfl
      · rw [ite_eq_right, zero_mul]; exact fun k => hb (Subtype.ext (Subtype.ext k.symm))
      · rw [ite_eq_right, zero_mul]; exact fun k => h (k ▸ b.2)
  have obs' : ∀ φ : V → ℝ, (∑ v, c1 v * rt (fun p => φ (e p)) v + ∑ v, c2 v * md (fun p => φ (e p)) v) = ∑ a, c a * φ ⟨θ (x a), hV _ (xV a)⟩ := fun φ => by
    simp only [hc1, hc2, sum_mul]
    rw [sum_comm, sum_comm (s := (univ : Finset F)), ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : N (x a)
    · rw [sum_eq_single (⟨⟨x a, xV a⟩, h⟩ : A) (fun b _ hb => ?_) (by simp), sum_eq_zero fun b _ => ?_, add_zero, ite_eq_left rfl]
      · rfl
      · rw [ite_eq_right, zero_mul]; exact fun k => b.2.1 (k ▸ h)
      · rw [ite_eq_right, zero_mul]; exact fun k => hb (Subtype.ext (Subtype.ext k.symm))
    · have g := (hx a).resolve_left h
      rw [sum_eq_zero fun b _ => ?_, sum_eq_single (⟨⟨x a, xV a⟩, h, g⟩ : F) (fun b _ hb => ?_) (by simp), zero_add, ite_eq_left rfl]
      · have : (⟨θ (x a), hV _ (xV a)⟩ : V) = ⟨x a, xV a⟩ := Subtype.ext g
        rw [this]; rfl
      · rw [ite_eq_right, zero_mul]; exact fun k => hb (Subtype.ext (Subtype.ext k.symm))
      · rw [ite_eq_right, zero_mul]; exact fun k => h (k ▸ b.2)
  have eq := ev_equiv hρ e (fun a b : V => K a b) fun φ => (∑ v, c1 v * lf φ v + ∑ v, c2 v * md φ v) * (∑ v, c1 v * rt φ v + ∑ v, c2 v * md φ v)
  rw [← eq] at key
  simp only [obs, obs'] at key
  refine key.trans_eq ?_
  have T : ∀ a b, Tm (nsq (ι := V)) fun φ => c a * c b * (φ ⟨x a, xV a⟩ * φ ⟨θ (x b), hV _ (xV b)⟩) := fun a b => (Tm.const _).mul ((tm_coord _).mul (tm_coord _))
  have ex : ∀ φ : V → ℝ, (∑ a, c a * φ ⟨x a, xV a⟩) * ∑ a, c a * φ ⟨θ (x a), hV _ (xV a)⟩ = ∑ a, ∑ b, c a * c b * (φ ⟨x a, xV a⟩ * φ ⟨θ (x b), hV _ (xV b)⟩) := fun φ => by
    rw [sum_mul_sum]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [ex]
  let KV : Matrix V V ℝ := fun a b => K a b
  change ev ρ KV _ = _
  rw [ev_sum hρ _ _ fun a => Tm.sum nsq_nonneg _ fun b => T a b]
  refine sum_congr rfl fun a _ => ?_
  rw [ev_sum hρ _ _ fun b => T a b]
  refine sum_congr rfl fun b _ => ?_
  rw [ev_mul]
  unfold gV
  rw [dite_eq_left ⟨xV a, hV _ (xV b)⟩]; rfl

/-- **Reflection positivity** in infinite volume. -/
theorem rp_inf (hρ : Law ρ) (M : Mirror K θ N) (fin : ∀ x y, gInf ρ K x y ≠ ∞) {ι : Type*} [Fintype ι] (x : ι → Fin d → ℤ)
    (hx : ∀ a, N (x a) ∨ θ (x a) = x a) (c : ι → ℝ) : 0 ≤ ∑ a, ∑ b, c a * c b * (gInf ρ K (x a) (θ (x b))).toReal := by
  classical
  have mono : ∀ x y, Monotone fun V => ENNReal.ofReal (gV ρ K V x y) := fun x y V W h => ENNReal.ofReal_le_ofReal (gV_mono hρ M.nonneg h x y)
  have lim : ∀ x y, Tendsto (fun V => gV ρ K V x y) atTop (𝓝 (gInf ρ K x y).toReal) := fun x y => by
    have := (ENNReal.tendsto_toReal (fin x y)).comp (tendsto_atTop_iSup (mono x y))
    refine this.congr fun V => ?_
    exact ENNReal.toReal_ofReal (gV_nonneg hρ M.nonneg V x y)
  -- symmetric volumes
  set s : Finset (Fin d → ℤ) → Finset (Fin d → ℤ) := fun V => V ∪ V.image θ with hs
  have st : Tendsto s atTop atTop := tendsto_atTop_mono (fun V => subset_union_left) tendsto_id
  have L : Tendsto (fun V => ∑ a, ∑ b, c a * c b * gV ρ K (s V) (x a) (θ (x b))) atTop (𝓝 (∑ a, ∑ b, c a * c b * (gInf ρ K (x a) (θ (x b))).toReal)) :=
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ((lim _ _).comp st).const_mul _
  refine ge_of_tendsto L ?_
  filter_upwards [eventually_ge_atTop (univ.image x)] with V hV
  refine rp_vol hρ M (fun y hy => ?_) x (fun a => mem_union_left _ (hV (mem_image_of_mem _ (mem_univ a)))) hx c
  rcases mem_union.1 hy with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 h
    rw [M.inv]; exact mem_union_left _ hz

end inf

end DSTriviality.Spin
