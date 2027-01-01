import Mathlib

/-!
# Estimates in Schwartz space

`nn N` is the supremum of the seminorms of order at most `N` of Schwartz space.  Continuous linear maps (`nn_clm`) and continuous multilinear maps (`nn_mult`) are bounded by these norms; translations
(`nn_shift`) and multiplications with plane waves (`nn_mod`) are bounded with constants that grow polynomially.
-/

open Filter Topology MeasureTheory FourierTransform
open scoped SchwartzMap

namespace RealTime.Wick

section
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The supremum of the seminorms of order at most `N`. -/
noncomputable def nn (N : ℕ) : Seminorm ℂ 𝓢(E, ℂ) := (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℂ E ℂ)

lemma nn_ge {N k n : ℕ} (hk : k ≤ N) (hn : n ≤ N) (f : 𝓢(E, ℂ)) : SchwartzMap.seminorm ℂ k n f ≤ nn N f :=
  Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨hk, hn⟩))) f

lemma nn_le {N : ℕ} {f : 𝓢(E, ℂ)} {C : ℝ} (C0 : 0 ≤ C) (h : ∀ k ≤ N, ∀ n ≤ N, SchwartzMap.seminorm ℂ k n f ≤ C) : nn N f ≤ C :=
  Seminorm.finset_sup_apply_le C0 fun i hi => h i.1 (Prod.mk_le_mk.1 (Finset.mem_Iic.1 hi)).1 i.2 (Prod.mk_le_mk.1 (Finset.mem_Iic.1 hi)).2

lemma nn_mono {N N' : ℕ} (h : N ≤ N') (f : 𝓢(E, ℂ)) : nn N f ≤ nn N' f := nn_le (apply_nonneg _ _) fun _ hk _ hn => nn_ge (hk.trans h) (hn.trans h) f

lemma nn_weight {N k n : ℕ} (hk : k ≤ N) (hn : n ≤ N) (f : 𝓢(E, ℂ)) (x : E) : (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ 2 ^ N * nn N f :=
  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, N)) hk hn f x

lemma nn_cont (N : ℕ) : Continuous (nn N : 𝓢(E, ℂ) → ℝ) := by
  refine Seminorm.continuous_of_le (q := ∑ i ∈ Finset.Iic (N, N), schwartzSeminormFamily ℂ E ℂ i) ?_ (Seminorm.finset_sup_le_sum _ _)
  have : ∀ s : Finset (ℕ × ℕ), (⇑(∑ i ∈ s, schwartzSeminormFamily ℂ E ℂ i) : 𝓢(E, ℂ) → ℝ) = fun f => ∑ i ∈ s, schwartzSeminormFamily ℂ E ℂ i f := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => ext f; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, FunLike.coe_add, ih]; ext f; simp [Finset.sum_insert ha]
  rw [this]
  exact continuous_finsetSum _ fun i _ => (schwartz_withSeminorms ℂ E ℂ).continuous_seminorm i

lemma sup_le (s : Finset (ℕ × ℕ)) : ∃ N, ∀ f : 𝓢(E, ℂ), s.sup (schwartzSeminormFamily ℂ E ℂ) f ≤ nn N f := by
  refine ⟨s.sup fun i => max i.1 i.2, fun f => Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi => ?_⟩
  have := Finset.le_sup (f := fun i : ℕ × ℕ => max i.1 i.2) hi
  exact nn_ge ((le_max_left _ _).trans this) ((le_max_right _ _).trans this) f

/-- A continuous seminorm is bounded by one of the norms `nn N`. -/
lemma nn_of_cont {q : Seminorm ℂ 𝓢(E, ℂ)} (hq : Continuous q) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f, q f ≤ C * nn N f := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ) q hq
  obtain ⟨N, hN⟩ := sup_le (E := E) s
  exact ⟨N, C, C.2, fun f => (Seminorm.le_def.1 h f).trans (mul_le_mul_of_nonneg_left (hN f) C.2)⟩

lemma nn_clm (A : 𝓢(E, ℂ) →L[ℂ] 𝓢(E', ℂ)) (N : ℕ) : ∃ (N' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f, nn N (A f) ≤ C * nn N' f :=
  nn_of_cont (q := (nn N).comp (A : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E', ℂ))) ((nn_cont N).comp A.continuous)

/-- **Translations.** -/
lemma nn_shift (N : ℕ) (v : E) (f : 𝓢(E, ℂ)) : nn N (SchwartzMap.compSubConstCLM ℂ v f) ≤ 2 ^ N * (1 + ‖v‖) ^ N * nn N f := by
  refine nn_le (by positivity) fun k hk n hn => SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  have e : iteratedFDeriv ℝ n (SchwartzMap.compSubConstCLM ℂ v f) x = iteratedFDeriv ℝ n f (x - v) := iteratedFDeriv_comp_sub n v x
  rw [e]
  have a : ‖x‖ ≤ (1 + ‖v‖) * (1 + ‖x - v‖) := by nlinarith [norm_nonneg v, norm_nonneg (x - v), norm_sub_norm_le x v]
  calc _ ≤ ((1 + ‖v‖) * (1 + ‖x - v‖)) ^ k * ‖iteratedFDeriv ℝ n f (x - v)‖ := by gcongr
    _ = (1 + ‖v‖) ^ k * ((1 + ‖x - v‖) ^ k * ‖iteratedFDeriv ℝ n f (x - v)‖) := by rw [mul_pow, mul_assoc]
    _ ≤ (1 + ‖v‖) ^ N * (2 ^ N * nn N f) :=
      mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) hk) (nn_weight hk hn f _) (by positivity) (by positivity)
    _ = _ := by ring

/-- A neighbourhood of zero contains a ball for one of the norms `nn N`. -/
lemma nn_nhds {t : Set 𝓢(E, ℂ)} (ht : t ∈ 𝓝 (0 : 𝓢(E, ℂ))) : ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ f, nn N f < δ → f ∈ t := by
  obtain ⟨s, r, r0, h⟩ := ((schwartz_withSeminorms ℂ E ℂ).mem_nhds_iff _ _).1 ht
  obtain ⟨N, hN⟩ := sup_le (E := E) s
  exact ⟨N, r, r0, fun f hf => h ((Seminorm.mem_ball_zero _).2 ((hN f).trans_lt hf))⟩

/-- **Continuous multilinear functions are bounded.** -/
lemma nn_mult {n : ℕ} (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ h, ‖M h‖ ≤ C * ∏ i, nn N (h i) := by
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · exact ⟨0, ‖M 0‖, norm_nonneg _, fun h => by rw [Subsingleton.elim h 0]; simp⟩
  have z : M 0 = 0 := M.map_coord_zero ⟨0, n0⟩ rfl
  have b : {h | ‖M h‖ < 1} ∈ 𝓝 (0 : Fin n → 𝓢(E, ℂ)) := by
    have := (M.cont.norm.tendsto 0).eventually_lt_const (show ‖M 0‖ < 1 by rw [z]; simp)
    exact this
  rw [nhds_pi, Filter.mem_pi] at b
  obtain ⟨I, -, t, ht, hI⟩ := b
  choose N δ δ0 hN using fun i => nn_nhds (ht i)
  set N' := Finset.univ.sup N with hN'
  obtain ⟨d, d0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ δ i := by
    have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, n0⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' ne δ, (Finset.lt_inf'_iff _).2 fun i _ => δ0 i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  have key : ∀ h : Fin n → 𝓢(E, ℂ), (∀ i, nn N' (h i) < d) → ‖M h‖ < 1 := fun h hh => hI fun i _ =>
    hN i (h i) (((nn_mono (Finset.le_sup (Finset.mem_univ i)) _).trans_lt (hh i)).trans_le (hd i))
  refine ⟨N', (2 / d) ^ n, by positivity, fun h => ?_⟩
  have e : ∀ ε : ℝ, 0 < ε → ‖M h‖ ≤ (2 / d) ^ n * ∏ i, (nn N' (h i) + ε) := fun ε ε0 => by
    have p : ∀ i, 0 < nn N' (h i) + ε := fun i => add_pos_of_nonneg_of_pos (apply_nonneg _ _) ε0
    set c : Fin n → ℝ := fun i => d / 2 / (nn N' (h i) + ε) with hc
    have c0 : ∀ i, 0 < c i := fun i => div_pos (by positivity) (p i)
    have := key (fun i => (c i : ℂ) • h i) fun i => by
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (c0 i).le, hc]
      simp only
      rw [div_mul_eq_mul_div, div_lt_iff₀ (p i)]
      have := apply_nonneg (nn N') (h i)
      nlinarith
    rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, norm_prod] at this
    simp only [Complex.norm_real, fun i => Real.norm_of_nonneg (c0 i).le] at this
    have q : 0 < ∏ i, c i := Finset.prod_pos fun i _ => c0 i
    have r : (∏ i, c i) * ((2 / d) ^ n * ∏ i, (nn N' (h i) + ε)) = 1 := by
      have : (2 / d) ^ n = ∏ _i : Fin n, 2 / d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [this, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      have := (p i).ne'
      simp only [hc]; field_simp
    refine le_of_mul_le_mul_left (?_ : (∏ i, c i) * _ ≤ (∏ i, c i) * _) q
    rw [r]; exact this.le
  have l : Tendsto (fun ε : ℝ => (2 / d) ^ n * ∏ i, (nn N' (h i) + ε)) (𝓝[>] 0) (𝓝 ((2 / d) ^ n * ∏ i, (nn N' (h i) + 0))) := by
    have c : Continuous fun ε : ℝ => (2 / d) ^ n * ∏ i, (nn N' (h i) + ε) := by fun_prop
    exact (c.tendsto 0).mono_left nhdsWithin_le_nhds
  simp only [add_zero] at l
  exact ge_of_tendsto l (eventually_mem_nhdsWithin.mono fun ε hε => e ε hε)

/-! ### Convergence of series -/

lemma sum_app {ι : Type*} (t : Finset ι) (f : ι → 𝓢(E, ℂ)) (y : E) : (∑ i ∈ t, f i) y = ∑ i ∈ t, f i y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- **A series converges in Schwartz space** if it converges at every point and all its seminorms are summable. -/
theorem nn_hasSum {ι : Type*} {f : ι → 𝓢(E, ℂ)} {F : 𝓢(E, ℂ)} (pt : ∀ x, HasSum (fun i => f i x) (F x)) (s : ∀ N, Summable fun i => nn N (f i)) : HasSum f F := by
  classical
  have sm : ∀ k n, Summable fun i => SchwartzMap.seminorm ℂ k n (f i) := fun k n =>
    Summable.of_nonneg_of_le (fun _ => apply_nonneg _ _) (fun i => nn_ge (le_max_left k n) (le_max_right k n) _) (s (max k n))
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun ⟨k, n⟩ ε ε0 => ?_
  have tl := tendsto_tsum_compl_atTop_zero fun i => SchwartzMap.seminorm ℂ k n (f i)
  filter_upwards [tl.eventually_lt_const ε0] with t ht
  refine lt_of_le_of_lt ?_ ht
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (tsum_nonneg fun _ => apply_nonneg _ _) fun x => ?_
  have e : (⇑(∑ i ∈ t, f i - F) : E → ℂ) = -fun y => ∑' i : {i // i ∉ t}, f i y := by
    funext y
    have := (pt y).summable.sum_add_tsum_subtype_compl t
    rw [(pt y).tsum_eq] at this
    change (∑ i ∈ t, f i) y - F y = -∑' i : {i // i ∉ t}, f i y
    rw [sum_app, ← this]; ring
  have d : iteratedFDeriv ℝ n (fun y => ∑' i : {i // i ∉ t}, f i y) x = ∑' i : {i // i ∉ t}, iteratedFDeriv ℝ n (f i) x :=
    iteratedFDeriv_tsum_apply (N := ⊤) (v := fun n (i : {i // i ∉ t}) => SchwartzMap.seminorm ℂ 0 n (f i)) (fun i => (f i).smooth ⊤) (fun n _ => (sm 0 n).subtype _)
      (fun n i x _ => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (f i) n x) (by exact_mod_cast le_top) x
  rw [e, iteratedFDeriv_neg, Pi.neg_apply, norm_neg, d]
  have s1 : Summable fun i : {i // i ∉ t} => ‖iteratedFDeriv ℝ n (f i) x‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (f i) n x) ((sm 0 n).subtype _)
  calc _ ≤ ‖x‖ ^ k * ∑' i : {i // i ∉ t}, ‖iteratedFDeriv ℝ n (f i) x‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm s1) (by positivity)
    _ = ∑' i : {i // i ∉ t}, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f i) x‖ := tsum_mul_left.symm
    _ ≤ _ := Summable.tsum_le_tsum (fun i => SchwartzMap.le_seminorm ℂ k n (f i) x) (s1.mul_left _) ((sm k n).subtype _)

end

end RealTime.Wick
