import RealTime.LatZero
import RealTime.LatOne
import RealTime.LatEvo

/-!
# The limit

`RR e f = exp(-massless f f/2) e(i k f)`: the vector of `exp(i φ(f))` in the Fock space.  `frame`: the lattice vectors converge to them.  `evo_lim`: the lattice evolution converges for all complex times `Re z ≥ 0`.
`weyl_lim`: the operators `exp(i φ(h))` of the lattice field at time zero converge to the Weyl operators.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
open FlatTriviality

namespace RealTime.Lat

open DSTriviality DSTriviality.Flat DSTriviality.OS

/-! ### Operators given on a total set -/

lemma ip_total {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {v : ι → K} (d : DenseRange (lc v)) {A : K →L[ℂ] K} (h : ∀ f g, inner ℂ (A (v f)) (A (v g)) = inner ℂ (v f) (v g)) (x : K) : ‖A x‖ = ‖x‖ := by
  refine d.induction_on x (isClosed_eq (A.continuous.norm) continuous_norm) fun c => ?_
  have : inner ℂ (A (lc v c)) (A (lc v c)) = inner ℂ (lc v c) (lc v c) := by
    simp only [lc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have : ‖A (lc v c)‖ ^ 2 = ‖lc v c‖ ^ 2 := by exact_mod_cast this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma dense_lc {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {v : ι → K} (d : Dense (Submodule.span ℂ (Set.range v) : Set K)) : DenseRange (lc v) := by
  have : Set.range (lc v) = (Submodule.span ℂ (Set.range v) : Set K) := by
    rw [← Finsupp.range_linearCombination]; rfl
  rw [DenseRange, this]; exact d

/-! ### The Fock space -/

/-! ### Evolutions -/

/-- An evolution without reference to vectors of test functions. -/
structure Bare {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (E : ℂ → G →L[ℂ] G) : Prop where
  zero : E 0 = 1
  add : ∀ z w : ℂ, 0 ≤ z.re → 0 ≤ w.re → E (z + w) = E z * E w
  contr : ∀ z : ℂ, 0 ≤ z.re → ∀ x, ‖E z x‖ ≤ ‖x‖
  adj : ∀ z : ℂ, 0 ≤ z.re → ∀ x y, inner ℂ (E z x) y = inner ℂ x (E (star z) y)
  holo : DifferentiableOn ℂ E {z | 0 < z.re}
  cont : ∀ x, ContinuousOn (fun z => E z x) {z | 0 ≤ z.re}

lemma bare {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {V : Test → G} {E : ℂ → G →L[ℂ] G} (P : Evolution V E) : Bare E := ⟨P.zero, P.add, P.contr, P.adj, P.holo, P.cont⟩

section evol
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] {E : ℂ → G →L[ℂ] G} (P : Bare E)
include P

omit [CompleteSpace G] in
lemma evo_of : Evo (E 1) E where
  pow n := by
    induction n with
    | zero => rw [Nat.cast_zero, P.zero, pow_zero]
    | succ n ih => rw [Nat.cast_succ, P.add _ _ (by simp) (by simp), ih, pow_succ]
  add := P.add
  contr := P.contr
  adj := P.adj
  holo := P.holo

omit [CompleteSpace G] in
lemma evol_inj {x : G} (h : E 1 x = 0) : x = 0 := by
  have st : ∀ n : ℕ, E (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) x = 0 := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      set t : ℂ := (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) with ht
      have t0 : 0 ≤ t.re := by rw [ht, Complex.ofReal_re]; positivity
      have e : E (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) = E t * E t := by rw [← P.add _ _ t0 t0]; congr 1; rw [ht]; push_cast; ring
      have s : star t = t := by rw [ht]; exact Complex.conj_ofReal _
      have := P.adj t t0 x (E t x)
      rw [s] at this
      change _ = inner ℂ x ((E t * E t) x) at this
      rw [← e, ih, inner_zero_right] at this
      exact inner_self_eq_zero.1 this
  have l : Tendsto (fun n : ℕ => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ)) atTop (𝓝[{z | 0 ≤ z.re}] 0) := tendsto_nhdsWithin_iff.2 ⟨by
    have := (Complex.continuous_ofReal.tendsto _).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rwa [Complex.ofReal_zero] at this, Eventually.of_forall fun n => by rw [Set.mem_ofPred_eq, Complex.ofReal_re]; positivity⟩
  have c := (P.cont x 0 (by simp)).tendsto.comp l
  rw [P.zero] at c
  exact (tendsto_nhds_unique (c.congr fun n => st n) tendsto_const_nhds : _ = _)

lemma evol_dense : DenseRange (E 1) := by
  have : (LinearMap.range (E 1).toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    refine evol_inj P ?_
    have := (Submodule.mem_orthogonal' _ _).1 hx (E 1 (E 1 x)) ⟨_, rfl⟩
    have a := P.adj 1 (by simp) x (E 1 x)
    rw [star_one] at a
    exact inner_self_eq_zero.1 (a.trans this)
  exact (Submodule.dense_iff_topologicalClosure_eq_top.2 this)

end evol

/-! ### The Fock space -/

/-- What is used about the Fock space of the free field: its exponential vectors `e` and the reconstructed evolution `E`. -/
structure FLim {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (e : OnePart → G) (E : ℂ → G →L[ℂ] G) : Prop where
  ip : ∀ φ ψ, inner ℂ (e φ) (e ψ) = Complex.exp (inner ℂ φ ψ)
  dense : Dense (Submodule.span ℂ (Set.range e) : Set G)
  rin : ∀ f g, PosTime f → PosTime g → inner ℂ ((Real.exp (-(freeCov f f) / 2) : ℂ) • e (Complex.I • kn f)) ((Real.exp (-(freeCov g g) / 2) : ℂ) • e (Complex.I • kn g))
    = Real.exp (-(freeCov (g - timeRefl f) (g - timeRefl f)) / 2)
  rev : Evolution (fun f => (Real.exp (-(freeCov f f) / 2) : ℂ) • e (Complex.I • kn f)) E

/-- The vector of `exp(i φ(f))`. -/
noncomputable def RR {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (e : OnePart → G) (f : PT) : G := (Real.exp (-(Gap.massless f.1 f.1) / 2) : ℂ) • e (Complex.I • kp f.1)

section fock
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {e : OnePart → G} {E : ℂ → G →L[ℂ] G} (F : FLim e E)
include F

omit F in
/-- It is the vector of the reconstruction. -/
lemma RR_eq (f : PT) : RR e f = (Real.exp (-(freeCov (√unit • f.1) (√unit • f.1)) / 2) : ℂ) • e (Complex.I • kn (√unit • f.1)) := by rw [unit_sq]; rfl

lemma RR_ip (f g : PT) : inner ℂ (RR e f) (RR e g) = Real.exp (-(Gap.massless (g.1 - timeRefl f.1) (g.1 - timeRefl f.1)) / 2) := by
  rw [RR_eq, RR_eq, F.rin _ _ (kp_ps _ f.2) (kp_ps _ g.2), refl_smul, show √unit • g.1 - √unit • timeRefl f.1 = √unit • (g.1 - timeRefl f.1) by ext y; simp [mul_sub], unit_sq]

lemma RR_dense : DenseRange (lc (RR e)) := by
  refine dense_lc (F.rev.dense.mono (Submodule.span_mono ?_))
  rintro _ ⟨f, hf, rfl⟩
  have u : √unit ≠ 0 := (Real.sqrt_pos.2 Gap.unit_pos).ne'
  refine ⟨⟨(√unit)⁻¹ • f, kp_ps _ hf⟩, ?_⟩
  rw [RR_eq]; dsimp only
  rw [show √unit • (√unit)⁻¹ • f = f by ext y; simp [u]]

lemma RR_shift (f : PT) : E 1 (RR e f) = RR e (shT 1 zero_le_one f) := by
  have := F.rev.euclid 1 zero_le_one (√unit • f.1) (kp_ps _ f.2)
  rw [RR_eq, RR_eq]
  rw [Complex.ofReal_one] at this
  exact this

omit F in
lemma RR_zero : RR e ⟨0, fun _ h => (h rfl).elim⟩ = e 0 := by
  have k0 : kp 0 = 0 := by
    have := kp_add (f := 0) (g := 0) (fun _ h => (h rfl).elim) fun _ h => (h rfl).elim
    rw [add_zero] at this; simpa using this
  have m0 : Gap.massless 0 0 = 0 := by simp [Gap.massless]
  rw [RR]; dsimp only; rw [k0, m0]; simp

lemma e_cont : Continuous e := by
  refine continuous_iff_continuousAt.2 fun φ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h : ∀ ψ, ‖e ψ - e φ‖ ^ 2 = Real.exp (‖ψ‖ ^ 2) - 2 * (Complex.exp (inner ℂ φ ψ)).re + Real.exp (‖φ‖ ^ 2) := fun ψ => by
    have n : ∀ χ, ‖e χ‖ ^ 2 = Real.exp (‖χ‖ ^ 2) := fun χ => by
      have := F.ip χ χ
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      have t : ((‖e χ‖ ^ 2 : ℝ) : ℂ) = ((Real.exp (‖χ‖ ^ 2) : ℝ) : ℂ) := by push_cast; exact this
      exact_mod_cast t
    rw [sq_sub, n, n, F.ip]
  have c : Tendsto (fun ψ => Real.exp (‖ψ‖ ^ 2) - 2 * (Complex.exp (inner ℂ φ ψ)).re + Real.exp (‖φ‖ ^ 2)) (𝓝 φ) (𝓝 (Real.exp (‖φ‖ ^ 2) - 2 * (Complex.exp (inner ℂ φ φ)).re + Real.exp (‖φ‖ ^ 2))) := by
    have : Continuous fun ψ => Real.exp (‖ψ‖ ^ 2) - 2 * (Complex.exp (inner ℂ φ ψ)).re + Real.exp (‖φ‖ ^ 2) := by
      have := Complex.continuous_re; fun_prop
    exact this.tendsto φ
  have z := h φ
  rw [sub_self, norm_zero, zero_pow two_ne_zero] at z
  rw [← z] at c
  have := c.sqrt
  simp only [← h, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at this
  exact this

end fock

/-! ### Convergence -/

section seq
variable {S : Site → ℝ} {J : ℝ} {ζ : ℝ → ℝ} {a : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (Site → ℝ)} (L : LSeq S J ζ a μ)
  {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] {v : ∀ n, Fut → H n} {T : ∀ n, H n →L[ℂ] H n} {W : ∀ n, ((Fin 3 → ℤ) →₀ ℝ) → H n →L[ℂ] H n}
  {E : ∀ n, ℂ → H n →L[ℂ] H n} (Q : ∀ n, Theory (μ n) (v n) (T n) (W n) (E n))
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] {e : OnePart → G} {EE : ℂ → G →L[ℂ] G} (F : FLim e EE)

include L Q F in
omit [∀ n, CompleteSpace (H n)] [CompleteSpace G] in
theorem frame : Frame (VV L.c.ap J ζ v) (RR e) := ⟨fun f g => by rw [RR_ip F]; exact gram_lim L Q f g, RR_dense F⟩

include Q in
omit [∀ n, CompleteSpace (H n)] in
lemma T_le (n : ℕ) (k : ℕ) (x : H n) : ‖(T n ^ k) x‖ ≤ ‖x‖ := by
  rw [← (Q n).evo.pow]; exact (Q n).evo.contr _ (by simp) x

include L Q F in
/-- **Convergence of the evolution**, in Euclidean and in real time. -/
theorem evo_lim {z : ℂ} (hz : 0 ≤ z.re) : OConv (VV L.c.ap J ζ v) (RR e) (fun n => E n (z / a n)) (EE z) := by
  have ap := L.c.ap
  have ka : Tendsto (fun n => a n * (⌈1 / a n⌉₊ : ℕ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 1) (h := fun n => 1 + a n) tendsto_const_nhds (by simpa using L.c.a0.const_add 1) (fun n => ?_) fun n => ?_
    · have := Nat.le_ceil (1 / a n); rw [div_le_iff₀ (ap n)] at this; dsimp only; linarith
    · have := ap n
      have h := (Nat.ceil_lt_add_one (show 0 ≤ 1 / a n by positivity)).le
      calc a n * (⌈1 / a n⌉₊ : ℕ) ≤ a n * (1 / a n + 1) := by gcongr
        _ = _ := by field_simp
  refine conv_evo (frame L Q F) (fun n => (Q n).evo.toEvo) (evo_of (bare F.rev)) (evol_dense (bare F.rev)) ap (k := fun n => ⌈1 / a n⌉₊) (Eventually.of_forall fun n => ?_) ka ?_ hz
  · exact Nat.one_le_ceil_iff.2 (by have := ap n; positivity)
  · refine OConv.of_v (Eventually.of_forall fun n x => T_le Q n _ x) (F.rev.contr 1 (by simp)) fun f => ?_
    rw [RR_shift F]
    refine Conv.of_near fun ε ε0 => ⟨_, _, conv_v (shT 1 zero_le_one f), by simpa using ε0, ?_⟩
    exact (shift_lim L Q zero_le_one ka f).eventually_lt_const ε0

/-! ### The field at time zero -/

include L in
/-- The smeared fields near time zero have bounded norms. -/
theorem ten_bdd (h : Test3) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ‖kp (ten ε h)‖ ≤ C := by
  obtain ⟨C, C0, bd⟩ := L.sharp_bdd h
  obtain ⟨ε₀, e0, nr⟩ := L.sharp_near h one_pos
  refine ⟨ε₀, C + 1, e0, fun ε εp εl => ?_⟩
  have m : Gap.massless (ten ε h) (ten ε h) ≤ (C + 1) ^ 2 := by
    refine le_of_tendsto (L.dist (ten ε h) (ten ε h)) ?_
    filter_upwards [bd, nr ε εp εl] with n h1 h2
    rw [← fld_cv (L.l2 n) (L.two n), real_inner_self_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [map_sub] at h2
    have := norm_sub_norm_le (fld (L.l2 n) (sm (qn J ζ (a n)) (a n) (ten ε h))) (fld (L.l2 n) (atZero (sharp J (ζ (a n)) (a n) h)))
    rw [norm_sub_rev] at this
    linarith
  -- `massless (θ f) f ≤ massless f f`
  have c : Gap.massless (timeRefl (ten ε h)) (ten ε h) ≤ Gap.massless (ten ε h) (ten ε h) := by
    rw [Gap.massless_eq, Gap.massless_eq]
    refine mul_le_mul_of_nonneg_left ?_ Gap.unit_pos.le
    have k := free_euclid
    have := k.nonneg (ten ε h - timeRefl (ten ε h))
    simp only [sub_l k, sub_r k, refl_inv k] at this
    rw [k.symm (ten ε h) (timeRefl (ten ε h))] at this
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have := kp_ip (ten_pos ε h) (ten_pos ε h)
  rw [inner_self_eq_norm_sq_to_K] at this
  have t : ‖kp (ten ε h)‖ ^ 2 = Gap.massless (timeRefl (ten ε h)) (ten ε h) := Complex.ofReal_injective (by push_cast; exact this)
  rw [t]; exact c.trans m

/-- `W h` is an isometry. -/
lemma Theory.W_iso {μ : ProbabilityMeasure (Site → ℝ)} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : Fut → H} {T : H →L[ℂ] H} {W : ((Fin 3 → ℤ) →₀ ℝ) → H →L[ℂ] H} {E : ℂ → H →L[ℂ] H}
    (Q : Theory μ v T W E) (h : (Fin 3 → ℤ) →₀ ℝ) (x : H) : ‖W h x‖ = ‖x‖ := by
  refine ip_total Q.dense (fun f g => ?_) x
  rw [Q.W_v h f (plus h f) rfl, Q.W_v h g (plus h g) rfl, Q.ip, Q.ip]
  exact KL_plus h f g

include F in
omit [CompleteSpace G] in
lemma weyl_iso {ψ : OnePart} {A : G →L[ℂ] G} (h : IsWeyl e ψ A) (x : G) : ‖A x‖ = ‖x‖ := by
  refine ip_total (dense_lc F.dense) (fun φ χ => ?_) x
  rw [h, h, inner_smul_left, inner_smul_right, F.ip, F.ip, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have n : inner ℂ (Complex.I • ψ) (Complex.I • ψ) = (‖ψ‖ : ℂ) ^ 2 := by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]; exact inner_self_eq_norm_sq_to_K ψ
  have s : (starRingEnd ℂ) (inner ℂ (Complex.I • ψ) φ) = inner ℂ φ (Complex.I • ψ) := inner_conj_symm _ _
  rw [inner_add_left, inner_add_right, inner_add_right, n, map_sub, s]
  simp only [map_div₀, map_neg, map_pow, Complex.conj_ofReal, map_ofNat]; ring

/-- The sum of a field near time zero and another one. -/
noncomputable def tadd (ε : ℝ) (h : Test3) (g : PT) : PT := ⟨ten ε h + g.1, fun y hy => by
  by_cases k : ten ε h y = 0
  · refine g.2 y fun l => hy ?_
    rw [CompactlySupportedContinuousMap.add_apply, k, l, add_zero]
  · exact ten_pos ε h y k⟩

include L Q F in
omit [∀ n, CompleteSpace (H n)] [CompleteSpace G] in
/-- **The field at time zero converges.** -/
theorem weyl_lim {h : Test3} {ψ : OnePart} (hψ : IsSharp h ψ) {A : G →L[ℂ] G} (hA : IsWeyl e ψ A) : OConv (VV L.c.ap J ζ v) (RR e) (fun n => W n (sharp J (ζ (a n)) (a n) h)) A := by
  have Fr := frame L Q F
  refine OConv.of_v (Eventually.of_forall fun n x => ((Q n).W_iso _ x).le) (fun x => (weyl_iso F hA x).le) fun g => ?_
  -- the lattice side
  have lat : ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ᶠ n in atTop, ‖W n (sharp J (ζ (a n)) (a n) h) (VV L.c.ap J ζ v n g) - VV L.c.ap J ζ v n (tadd ε h g)‖ ≤ δ := fun δ δ0 => by
    obtain ⟨ε₀, e0, nr⟩ := L.sharp_near h δ0
    refine ⟨ε₀, e0, fun ε εp εl => (nr ε εp εl).mono fun n hn => ?_⟩
    rw [VV, VV, (Q n).W_v _ _ (plus _ _) rfl]
    refine ((Q n).near (L.l2 n) (L.sym n) _ _).trans ?_
    have : (plus (sharp J (ζ (a n)) (a n) h) (smF (L.c.ap n) (qn J ζ (a n)) g)).1 - (smF (L.c.ap n) (qn J ζ (a n)) (tadd ε h g)).1 = atZero (sharp J (ζ (a n)) (a n) h) - sm (qn J ζ (a n)) (a n) (ten ε h) := by
      change atZero _ + sm _ _ g.1 - sm _ _ (ten ε h + g.1) = _
      rw [sm_add (L.c.ap n)]; abel
    rw [this]; exact hn
  -- the norms in the limit
  have nl : Tendsto (fun ε => ‖RR e (tadd ε h g)‖) (𝓝[>] 0) (𝓝 ‖RR e g‖) := by
    refine Metric.tendsto_nhds.2 fun δ δ0 => ?_
    obtain ⟨ε₀, e0, nr⟩ := lat (δ / 2) (by linarith)
    filter_upwards [Ioc_mem_nhdsGT e0] with ε hε
    have t1 := ((conv_v (V := VV L.c.ap J ζ v) (W := RR e) (tadd ε h g)).norm Fr).sub ((conv_v (V := VV L.c.ap J ζ v) (W := RR e) g).norm Fr)
    have : |‖RR e (tadd ε h g)‖ - ‖RR e g‖| ≤ δ / 2 := by
      refine le_of_tendsto t1.abs ((nr ε hε.1 hε.2).mono fun n hn => ?_)
      rw [← (Q n).W_iso (sharp J (ζ (a n)) (a n) h) (VV L.c.ap J ζ v n g), abs_sub_comm]
      exact (abs_norm_sub_norm_le _ _).trans hn
    rw [Real.dist_eq]; linarith
  -- the vectors in the limit
  have ec := e_cont F
  set χ : ℝ → OnePart := fun ε => Complex.I • kp (ten ε h + g.1) with hχ
  have χl : Tendsto χ (𝓝[>] 0) (𝓝 (Complex.I • kp g.1 + Complex.I • ψ)) := by
    have := ((kp_ten hψ).add_const (kp g.1)).const_smul Complex.I
    rw [smul_add, add_comm] at this
    refine this.congr fun ε => ?_
    rw [hχ]; dsimp only; rw [kp_add (ten_pos ε h) g.2]
  have en : ∀ φ, 0 < ‖e φ‖ := fun φ => norm_pos_iff.2 fun h => by
    have := F.ip φ φ; rw [h, inner_zero_left] at this; exact Complex.exp_ne_zero _ this.symm
  have rl : Tendsto (fun ε => RR e (tadd ε h g)) (𝓝[>] 0) (𝓝 (A (RR e g))) := by
    have r1 : ∀ ε, RR e (tadd ε h g) = ((‖RR e (tadd ε h g)‖ / ‖e (χ ε)‖ : ℝ) : ℂ) • e (χ ε) := fun ε => by
      have : RR e (tadd ε h g) = ((Real.exp (-(Gap.massless (ten ε h + g.1) (ten ε h + g.1)) / 2) : ℝ) : ℂ) • e (χ ε) := rfl
      rw [this, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_div_cancel_right₀ _ (en _).ne']
    have t := ((Complex.continuous_ofReal.tendsto _).comp (nl.div ((ec.norm.tendsto _).comp χl) (en _).ne')).smul ((ec.tendsto _).comp χl)
    have re : (inner ℂ ψ (kp g.1)).im = 0 := by
      have l := (Complex.continuous_im.tendsto _).comp ((kp_ten hψ).inner (tendsto_const_nhds (x := kp g.1)))
      refine tendsto_nhds_unique l (tendsto_const_nhds.congr fun ε => ?_)
      change 0 = (inner ℂ (kp (ten ε h)) (kp g.1)).im
      rw [kp_ip (ten_pos ε h) g.2, Complex.ofReal_im]
    have a1 : A (RR e g) = ((Real.exp (-(Gap.massless g.1 g.1) / 2) * Real.exp (-‖ψ‖ ^ 2 / 2 - (inner ℂ ψ (kp g.1)).re) : ℝ) : ℂ) • e (Complex.I • kp g.1 + Complex.I • ψ) := by
      rw [RR, map_smul, hA, smul_smul]
      congr 1
      have : inner ℂ (Complex.I • ψ) (Complex.I • kp g.1) = ((inner ℂ ψ (kp g.1)).re : ℂ) := by
        rw [inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
        exact Complex.ext (by simp) (by simpa using re)
      rw [this]; push_cast; rfl
    have a2 : A (RR e g) = ((‖RR e g‖ / ‖e (Complex.I • kp g.1 + Complex.I • ψ)‖ : ℝ) : ℂ) • e (Complex.I • kp g.1 + Complex.I • ψ) := by
      have n := weyl_iso F hA (RR e g)
      rw [← n, a1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_div_cancel_right₀ _ (en _).ne']
    rw [a2]
    exact t.congr fun ε => (r1 ε).symm
  refine Conv.of_near fun δ δ0 => ?_
  obtain ⟨ε₀, e0, nr⟩ := lat (δ / 2) (by linarith)
  obtain ⟨ε, h1, h2⟩ := (((Metric.tendsto_nhds.1 rl) δ δ0).and (Ioc_mem_nhdsGT e0)).exists
  refine ⟨_, _, conv_v (tadd ε h g), by rw [← dist_eq_norm, dist_comm]; exact h1, (nr ε h2.1 h2.2).mono fun n hn => by linarith⟩

end seq

end RealTime.Lat
