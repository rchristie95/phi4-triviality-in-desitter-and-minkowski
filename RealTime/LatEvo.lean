import RealTime.LatSoft

/-!
# The semigroup of a positive contraction with a kernel

`exists_evo`: for `0 ≤ T ≤ 1` there is `E z = exp(-zH)`, `Re z ≥ 0`, with `E n = T ^ n`.  On the kernel of `T` (infinite energy) the unitary group is put equal to the identity: `EvoK`.
`EvoK.unique`: `T` determines `E`.  `s ↦ E (i s)` is a strongly continuous unitary group.
-/

open Filter Topology Complex
open scoped ComplexOrder

namespace RealTime.Lat

open DSTriviality.OS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {T : H →L[ℂ] H} {E E' : ℂ → H →L[ℂ] H}

lemma inv_ker (A0 : 0 ≤ T) (x : H) : T x ∈ (LinearMap.ker T.toLinearMap)ᗮ := by
  have sa := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (IsSelfAdjoint.of_nonneg A0))
  intro y hy
  have hy : T y = 0 := hy
  have := sa y x
  change inner ℂ (T y) x = inner ℂ y (T x) at this
  rw [← this, hy, inner_zero_left]

/-- The range is dense in the complement of the kernel. -/
lemma dense_ker (A0 : 0 ≤ T) {x : H} (hx : x ∈ (LinearMap.ker T.toLinearMap)ᗮ) {ε : ℝ} (ε0 : 0 < ε) : ∃ y ∈ (LinearMap.ker T.toLinearMap)ᗮ, ‖x - T y‖ < ε := by
  have sa := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (IsSelfAdjoint.of_nonneg A0))
  set R := LinearMap.range T.toLinearMap with hR
  have sub : Rᗮ ≤ LinearMap.ker T.toLinearMap := fun y hy => by
    change T y = 0
    have := hy (T (T y)) ⟨T y, rfl⟩
    have e := sa (T y) y
    change inner ℂ (T (T y)) y = inner ℂ (T y) (T y) at e
    rw [e] at this
    exact inner_self_eq_zero.1 this
  have : x ∈ Rᗮᗮ := Submodule.orthogonal_le sub hx
  rw [Submodule.orthogonal_orthogonal_eq_closure] at this
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 this ε ε0
  rw [dist_eq_norm] at hy
  have : IsClosed (LinearMap.ker T.toLinearMap : Set H) := T.isClosed_ker
  have : CompleteSpace (LinearMap.ker T.toLinearMap) := this.completeSpace_coe
  obtain ⟨a, ha, b, hb, e⟩ := (LinearMap.ker T.toLinearMap).exists_add_mem_mem_orthogonal y
  refine ⟨b, hb, ?_⟩
  have h0 : T a = 0 := ha
  have : T y = T b := by rw [e, map_add, h0, zero_add]
  rw [← this]; exact hy

/-- **`T` determines `E`.** -/
theorem EvoK.unique (h : EvoK T E) (h' : EvoK T E') {z : ℂ} (hz : 0 ≤ z.re) : E z = E' z := by
  rcases hz.eq_or_lt with q | q
  · have hz' : z = I * (z.im : ℂ) := by apply Complex.ext <;> simp [← q]
    have A0 := h.toEvo.pos
    have : IsClosed (LinearMap.ker T.toLinearMap : Set H) := T.isClosed_ker
    have : CompleteSpace (LinearMap.ker T.toLinearMap) := this.completeSpace_coe
    have r : ∀ y, E z (T y) = E' z (T y) := fun y => by
      have a := congrArg (fun A : H →L[ℂ] H => A y) (h.add z 1 hz (by simp))
      have b := congrArg (fun A : H →L[ℂ] H => A y) (h'.add z 1 hz (by simp))
      have p : 0 < (z + 1).re := by rw [add_re, one_re]; linarith
      change _ = E z (E 1 y) at a
      change _ = E' z (E' 1 y) at b
      rw [h.toEvo.one] at a
      rw [h'.toEvo.one] at b
      rw [← a, ← b, h.toEvo.eq_pw p, h'.toEvo.eq_pw p]
    ext x
    obtain ⟨a, ha, b, hb, e⟩ := (LinearMap.ker T.toLinearMap).exists_add_mem_mem_orthogonal x
    have k1 : E z a = E' z a := by rw [hz', h.ker _ a ha, h'.ker _ a ha]
    have k2 : E z b = E' z b := by
      refine eq_of_forall_dist_le fun ε ε0 => ?_
      obtain ⟨y, -, hy⟩ := dense_ker A0 hb (half_pos ε0)
      rw [dist_eq_norm]
      have e : E z b - E' z b = E z (b - T y) - E' z (b - T y) := by rw [map_sub, map_sub, r]; abel
      rw [e]
      have := norm_sub_le (E z (b - T y)) (E' z (b - T y))
      have := h.contr z hz (b - T y)
      have := h'.contr z hz (b - T y)
      linarith
    rw [e, map_add, map_add, k1, k2]
  · rw [h.toEvo.eq_pw q, h'.toEvo.eq_pw q]

/-- Vectors of zero energy. -/
theorem Evo.fix (h : Evo T E) {x : H} (hx : T x = x) {z : ℂ} (hz : 0 ≤ z.re) : E z x = x := by
  have p : ∀ {w : ℂ}, 0 < w.re → E w x = x := fun {w} hw => by
    rw [h.eq_pw hw]
    refine eq_of_forall_dist_le fun ε ε0 => ?_
    have n : 0 < 2 * (‖x‖ + 1) := by positivity
    obtain ⟨N, c, hc⟩ := poly_pow hw (ε := ε / (2 * (‖x‖ + 1))) (by positivity)
    have a := pw_poly h.pos h.nrm le_rfl hw (by positivity) hc
    have b := hc 1 zero_le_one le_rfl
    simp only [Nat.cast_one, one_mul, pow_one] at a
    simp only [ofReal_one, one_cpow, one_pow, mul_one] at b
    have pw : ∀ j : ℕ, (T ^ j) x = x := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ]; change (T ^ j) (T x) = x; rw [hx, ih]
    have e : (∑ j ∈ Finset.range N, c j • T ^ j) x = (∑ j ∈ Finset.range N, c j) • x := by
      have := map_sum (ContinuousLinearMap.apply ℂ H x) (fun j => c j • T ^ j) (Finset.range N)
      change (∑ j ∈ Finset.range N, c j • T ^ j) x = ∑ j ∈ Finset.range N, (c j • T ^ j) x at this
      rw [this, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by change c j • (T ^ j) x = _; rw [pw]
    have a' := (DSTriviality.OS.pw T w - ∑ j ∈ Finset.range N, c j • T ^ j).le_opNorm x
    change ‖DSTriviality.OS.pw T w x - (∑ j ∈ Finset.range N, c j • T ^ j) x‖ ≤ _ at a'
    rw [e] at a'
    have b' : ‖(∑ j ∈ Finset.range N, c j) • x - x‖ ≤ ε / (2 * (‖x‖ + 1)) * ‖x‖ := by
      have : (∑ j ∈ Finset.range N, c j) • x - x = ((∑ j ∈ Finset.range N, c j) - 1) • x := by rw [sub_smul, one_smul]
      rw [this, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_sub_rev]; exact b
    have a'' := a'.trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))
    have f : ε / (2 * (‖x‖ + 1)) * ‖x‖ ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ n two_pos]; nlinarith [norm_nonneg x]
    rw [dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (DSTriviality.OS.pw T w x) ((∑ j ∈ Finset.range N, c j) • x) x
    linarith
  have a := congrArg (fun A : H →L[ℂ] H => A x) (h.add z 1 hz (by simp))
  change _ = E z (E 1 x) at a
  rw [h.one, hx, p (by rw [add_re, one_re]; linarith)] at a
  exact a.symm

lemma E_nat {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {S : ℝ → K →L[ℂ] K} (CS : CSemi S) (n : ℕ) : DSTriviality.OS.E S n = S 1 ^ n := by
  have e1 : DSTriviality.OS.E S 1 = S 1 := by
    have := CS.E_ofReal zero_le_one
    rwa [ofReal_one] at this
  induction n with
  | zero => rw [Nat.cast_zero, CS.E_zero, pow_zero]
  | succ n ih =>
    have := CS.E_add (z := n) (w := 1) (by simp) (by simp)
    rw [Nat.cast_succ, this, ih, e1, pow_succ]

section ex
variable (A0 : 0 ≤ T) (A1 : ‖T‖ ≤ 1)
include A0 A1

/-- **Existence.** -/
theorem exists_evo : ∃ E : ℂ → H →L[ℂ] H, EvoK T E ∧ (∀ x, Continuous fun s : ℝ => E (I * s) x) ∧ ∀ x ∈ (LinearMap.ker T.toLinearMap)ᗮ, ContinuousOn (fun z => E z x) {z | 0 ≤ z.re} := by
  classical
  set K := LinearMap.ker T.toLinearMap with hK
  have cK : IsClosed (K : Set H) := T.isClosed_ker
  have : CompleteSpace K := cK.completeSpace_coe
  -- the restriction to the complement of the kernel
  let P : H →L[ℂ] Kᗮ := (Kᗮ).orthogonalProjectionOnto
  let ι : Kᗮ →L[ℂ] H := Kᗮ.subtypeL
  let Q : H →L[ℂ] H := 1 - ι ∘L P
  have Pι : ∀ x, P (ι x) = x := fun x => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  have QK : ∀ x, Q x ∈ K := fun x => by
    have := Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) x
    rw [Submodule.orthogonal_orthogonal] at this
    exact this
  have PK : ∀ x ∈ K, P x = 0 := fun x hx => by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]; exact hx
  have dec : ∀ x, x = ι (P x) + Q x := fun x => by change x = ι (P x) + (x - ι (P x)); abel
  let B : Kᗮ →L[ℂ] Kᗮ := P ∘L T ∘L ι
  have ιB : ∀ x, ι (B x) = T (ι x) := fun x => by
    have m : T (ι x) ∈ Kᗮ := inv_ker A0 _
    change ι (P (ι ⟨_, m⟩)) = _
    rw [Pι]; rfl
  have TιP : ∀ x, T x = ι (B (P x)) := fun x => by
    have h0 : T (Q x) = 0 := QK x
    conv_lhs => rw [dec x, map_add, h0, add_zero]
    exact (ιB _).symm
  have ip : ∀ x y : Kᗮ, inner ℂ x y = inner ℂ (ι x) (ι y) := fun _ _ => rfl
  have nι : ∀ x : Kᗮ, ‖ι x‖ = ‖x‖ := fun _ => rfl
  have B0 : 0 ≤ B := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def] at A0
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · change inner ℂ (B x) y = inner ℂ x (B y)
      rw [ip, ip, ιB, ιB]; exact A0.1 _ _
    · have := A0.2 (ι x)
      rw [ContinuousLinearMap.reApplyInnerSelf_apply] at this ⊢
      rw [ip, ιB]; exact this
  have B1 : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun x => by
    rw [← nι, ιB, ← nι x]; exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right A1 (norm_nonneg _))
  have dB : DenseRange B := fun x => Metric.mem_closure_iff.2 fun ε ε0 => by
    obtain ⟨y, hy, h⟩ := dense_ker A0 x.2 ε0
    refine ⟨B ⟨y, hy⟩, ⟨_, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← nι, map_sub, ιB]; exact h
  -- the semigroup
  let S : ℝ → Kᗮ →L[ℂ] Kᗮ := fun t => if t = 0 then 1 else pw B t
  have Sp : ∀ {t : ℝ}, 0 < t → S t = pw B t := fun h => ite_eq_right h.ne'
  have CS : CSemi S := by
    refine ⟨ite_eq_left rfl, fun s t hs ht => ?_, fun t ht x y => ?_, fun t ht x => ?_, fun x => ?_⟩
    · rcases hs.eq_or_lt with a | a
      · rw [← a, zero_add, show S 0 = 1 from ite_eq_left rfl, one_mul]
      rcases ht.eq_or_lt with b | b
      · rw [← b, add_zero, show S 0 = 1 from ite_eq_left rfl, mul_one]
      rw [Sp a, Sp b, Sp (add_pos a b), ofReal_add, pw_add B0 (by simpa using a) (by simpa using b)]
    · rcases ht.eq_or_lt with a | a
      · rw [← a, show S 0 = 1 from ite_eq_left rfl]; rfl
      · rw [Sp a]
        have : IsSelfAdjoint (pw B t) := by
          unfold IsSelfAdjoint; rw [pw_star B0]; congr 1
        exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 this) x y
    · rcases ht.eq_or_lt with a | a
      · rw [← a, show S 0 = 1 from ite_eq_left rfl]; rfl
      · rw [Sp a]
        have := (pw B t).le_opNorm x
        exact this.trans (mul_le_of_le_one_left (norm_nonneg _) (pw_norm B0 B1 (by simpa using a)))
    · have b : ∀ t : ℝ, 0 < t → ∀ x, ‖S t x‖ ≤ ‖x‖ := fun t a x => by
        rw [Sp a]; exact ((pw B t).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (pw_norm B0 B1 (by simpa using a)))
      have r : ∀ y, Tendsto (fun t => S t (B y)) (𝓝[>] 0) (𝓝 (B y)) := fun y => by
        have c : ContinuousAt (fun t : ℝ => pw B ((t : ℂ) + 1) y) 0 := by
          have d := (pw_diff B0 B1 (w := ((0 : ℝ) : ℂ) + 1) (by simp)).continuousAt
          have e : ContinuousAt (fun t : ℝ => (t : ℂ) + 1) 0 := (continuous_ofReal.add continuous_const).continuousAt
          exact ((ContinuousLinearMap.apply ℂ (Kᗮ) y).continuous.continuousAt).comp (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + 1) d e)
        have c := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simp only [ofReal_zero, zero_add, pw_one B0] at c
        refine c.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Sp ht, pw_add B0 (by simpa using ht) (by simp), pw_one B0]; rfl
      refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
      obtain ⟨y, hy⟩ := dB.exists_dist_lt x (show 0 < ε / 3 by linarith)
      filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.1 (r y) (ε / 3) (by linarith)] with t h1 h2
      have h3 : dist (S t x) (S t (B y)) ≤ dist x (B y) := by rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact b t h1 _
      have := dist_triangle4 (S t x) (S t (B y)) (B y) x
      rw [dist_comm (B y) x] at this
      linarith
  have S1 : S 1 = B := by rw [Sp one_pos, ofReal_one, pw_one B0]
  have EE : ∀ n : ℕ, DSTriviality.OS.E S n = B ^ n := fun n => by rw [E_nat CS, S1]
  let E : ℂ → H →L[ℂ] H := fun z => ι ∘L DSTriviality.OS.E S z ∘L P + if z.re = 0 then Q else 0
  have Ea : ∀ z x, E z x = ι (DSTriviality.OS.E S z (P x)) + if z.re = 0 then Q x else 0 := fun z x => by
    change ι (DSTriviality.OS.E S z (P x)) + (if z.re = 0 then Q else 0) x = _
    split_ifs <;> rfl
  have PE : ∀ z x, P (E z x) = DSTriviality.OS.E S z (P x) := fun z x => by
    rw [Ea, map_add, Pι]
    have : P (if z.re = 0 then Q x else 0) = 0 := by split_ifs; exacts [PK _ (QK x), map_zero _]
    rw [this, add_zero]
  have Qι : ∀ x, Q (ι x) = 0 := fun x => by change ι x - ι (P (ι x)) = 0; rw [Pι, sub_self]
  have QQ : ∀ x, Q (Q x) = Q x := fun x => by change Q x - ι (P (Q x)) = Q x; rw [PK _ (QK x), map_zero, sub_zero]
  have QE : ∀ z x, Q (E z x) = if z.re = 0 then Q x else 0 := fun z x => by
    rw [Ea, map_add, Qι, zero_add]; split_ifs; exacts [QQ x, map_zero _]
  have or : ∀ x y, inner ℂ (ι x) (Q y) = 0 := fun x y => Submodule.inner_left_of_mem_orthogonal (QK y) x.2
  have or' : ∀ x y, inner ℂ (Q y) (ι x) = 0 := fun x y => Submodule.inner_right_of_mem_orthogonal (QK y) x.2
  have sq : ∀ x y, ‖ι x + Q y‖ ^ 2 = ‖x‖ ^ 2 + ‖Q y‖ ^ 2 := fun x y => by
    rw [norm_add_sq (𝕜 := ℂ), or, map_zero, mul_zero, add_zero, nι]
  have Qa : ∀ x y, inner ℂ (Q x) y = inner ℂ (Q x) (Q y) := fun x y => by
    conv_lhs => rw [dec y, inner_add_right, or', zero_add]
  have Qb : ∀ x y, inner ℂ x (Q y) = inner ℂ (Q x) (Q y) := fun x y => by
    conv_lhs => rw [dec x, inner_add_left, or, zero_add]
  have Pa : ∀ x y, inner ℂ (ι x) y = inner ℂ x (P y) := fun x y => by
    conv_lhs => rw [dec y, inner_add_right, or, add_zero]
    rfl
  have Pb : ∀ x y, inner ℂ x (ι y) = inner ℂ (P x) y := fun x y => by
    conv_lhs => rw [dec x, inner_add_left, or', add_zero]
    rfl
  have co : ∀ x ∈ Kᗮ, ContinuousOn (fun z => E z x) {z | 0 ≤ z.re} := fun x hx => by
    have : ∀ z, E z x = ι (DSTriviality.OS.E S z (P x)) := fun z => by
      have q : Q x = 0 := Qι ⟨x, hx⟩
      rw [Ea, q, ite_self, add_zero]
    simp only [this]
    exact ι.continuous.comp_continuousOn (CS.E_cont _)
  have kr : ∀ (s : ℝ) (x : H), T x = 0 → E (I * s) x = x := fun s x hx => by
    rw [Ea, PK x hx, map_zero, map_zero, zero_add, ite_eq_left (by simp)]
    change x - ι (P x) = x
    rw [PK x hx, map_zero, sub_zero]
  refine ⟨E, ⟨⟨fun n => ?_, fun z w hz hw => ?_, fun z hz x => ?_, fun z hz x y => ?_, ?_⟩, kr⟩, fun x => ?_, co⟩
  · ext x
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [Ea, EE, ite_eq_left (by simp)]; exact (dec x).symm
    · rw [Ea, EE, ite_eq_right (by rw [natCast_re]; exact_mod_cast h.ne'), add_zero]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : ∀ m : ℕ, ι ((B ^ (m + 1)) (P x)) = (T ^ (m + 1)) x := fun m => by
        induction m with
        | zero => simp only [zero_add, pow_one]; exact (TιP x).symm
        | succ m ih =>
          rw [pow_succ', pow_succ' T]
          change ι (B ((B ^ (m + 1)) (P x))) = T ((T ^ (m + 1)) x)
          rw [ιB, ih]
      exact this m
  · ext x
    change E (z + w) x = E z (E w x)
    rw [Ea, Ea z, PE, QE, CS.E_add hz hw, add_re]
    have : (z.re + w.re = 0) ↔ (z.re = 0 ∧ w.re = 0) := by constructor; · intro h; constructor <;> linarith
                                                           · rintro ⟨a, b⟩; linarith
    simp only [this, ite_and]; rfl
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have e1 : ‖E z x‖ ^ 2 = ‖DSTriviality.OS.E S z (P x)‖ ^ 2 + ‖if z.re = 0 then Q x else 0‖ ^ 2 := by
      have := sq (DSTriviality.OS.E S z (P x)) (E z x)
      rw [QE] at this
      rw [Ea]; exact this
    have e2 : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 := by rw [← sq, ← dec]
    rw [e1, e2]
    refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (CS.E_norm hz _) 2) ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  · rw [Ea, Ea, inner_add_left, inner_add_right, Pa, Pb, CS.E_adj hz]
    congr 1
    have : (star z).re = z.re := conj_re z
    rw [this]
    split_ifs
    · exact (Qa x y).trans (Qb x y).symm
    · simp
  · have : Set.EqOn E (fun z => ι ∘L DSTriviality.OS.E S z ∘L P) {z | 0 < z.re} := fun z hz => by
      have hz : 0 < z.re := hz
      change _ + (if z.re = 0 then Q else 0) = _
      rw [ite_eq_right hz.ne', add_zero]
    refine DifferentiableOn.congr (fun z hz => ?_) this
    have d := CS.E_diff z hz
    have d1 : DifferentiableWithinAt ℂ (fun z => DSTriviality.OS.E S z ∘L P) {z | 0 < z.re} z := ((ContinuousLinearMap.compL ℂ H Kᗮ Kᗮ).flip P).differentiableAt.comp_differentiableWithinAt z d
    exact ((ContinuousLinearMap.compL ℂ H Kᗮ H) ι).differentiableAt.comp_differentiableWithinAt z d1
  · have : ∀ s : ℝ, E (I * s) x = E (I * s) (ι (P x)) + Q x := fun s => by
      conv_lhs => rw [dec x, map_add, kr s (Q x) (QK x)]
    simp only [this]
    refine Continuous.add ?_ continuous_const
    exact (co _ (P x).2).comp_continuous (by fun_prop) fun s => by simp

end ex

omit [CompleteSpace H] in
/-- `E (i s)` is unitary. -/
lemma Evo.isom (h : Evo T E) (s : ℝ) (x y : H) : inner ℂ (E (I * s) x) (E (I * s) y) = inner ℂ x y := by
  have r : ∀ s : ℝ, 0 ≤ (I * (s : ℂ)).re := fun s => by simp
  rw [h.adj _ (r s)]
  have e : star (I * (s : ℂ)) = I * ((-s : ℝ) : ℂ) := by simp
  have : E (star (I * (s : ℂ))) * E (I * s) = 1 := by
    rw [e, ← h.add _ _ (r _) (r _)]
    have := h.pow 0
    rw [Nat.cast_zero, pow_zero] at this
    rw [← this]; congr 1; push_cast; ring
  exact congrArg (inner ℂ x) (congrArg (fun A : H →L[ℂ] H => A y) this)

end RealTime.Lat
