import DSTriviality.SphereGood

/-!
# The infinite system, and the bound on `W` for one spacing

`Approx J G U`: the two-point function `G` and `U = -U₄` on `ℤ⁴` are limits of those in finite sets, which are limits of block spins.
`one_spacing` is the improved tree bound for such a system, with (R), the convergence to the flat model at a few lattice steps, and the
monotonicity of the response as hypotheses.
-/

open Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Current

open Spin (Om Om_pos)

/-- `g`, `u` on the finite set `V` are limits of the correlations of block spins with exchangeable blocks and couplings at most `2JQ²`
between neighbours (Griffiths and Simon). -/
def BlockLim (V : Finset Z4) (J : ℝ≥0) (g : Z4 → Z4 → ℝ≥0∞) (u : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞) : Prop :=
  ∃ (b : ℕ → ℕ) (K : ∀ k, Sym2 (V × Fin (b k)) → ℝ≥0) (Q : ℕ → ℝ≥0),
    (∀ k, Exch (K k)) ∧ (∀ k, Near (K k) (Q k) (fun v w : V => nn (v : Z4) (w : Z4)) J) ∧
    (∀ x y : V, Tendsto (fun k => GG (K k) (Q k) x y) atTop (𝓝 (g x y))) ∧
    ∀ x y z t : V, Tendsto (fun k => U4B (K k) (Q k) x y z t) atTop (𝓝 (u x y z t))

/-- The infinite system is the limit of finite ones with free boundary; by Griffiths' inequality these have smaller two-point functions. -/
def Approx (J : ℝ≥0) (G : Z4 → Z4 → ℝ≥0∞) (U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞) : Prop :=
  ∃ (V : ℕ → Finset Z4) (g : ℕ → Z4 → Z4 → ℝ≥0∞) (u : ℕ → Z4 → Z4 → Z4 → Z4 → ℝ≥0∞),
    (∀ x, ∀ᶠ m in atTop, x ∈ V m) ∧ (∀ m, BlockLim (V m) J (g m) (u m)) ∧ (∀ m x y, g m x y ≤ G x y) ∧
    (∀ x y, Tendsto (fun m => g m x y) atTop (𝓝 (G x y))) ∧ ∀ x y z t, Tendsto (fun m => u m x y z t) atTop (𝓝 (U x y z t))

/-- The response in lattice units, `∑_y G(x, y) Ω(y)³`. -/
noncomputable def HI (G : Z4 → Z4 → ℝ≥0∞) (a : ℝ) (x : Z4) : ℝ≥0∞ := ∑' y, G x y * omw a y

/-- `∑ Ω³ Ω³ Ω³ Ω³ |U₄|`. -/
noncomputable def WI (U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞) (a : ℝ) : ℝ≥0∞ :=
  ∑' q : Z4 × Z4 × Z4 × Z4, (omw a q.1 : ℝ≥0∞) * omw a q.2.1 * omw a q.2.2.1 * omw a q.2.2.2 * U q.1 q.2.1 q.2.2.1 q.2.2.2

lemma lim_below {f : ℕ → Z4 → ℝ≥0∞} {F : Z4 → ℝ≥0∞} (h : ∀ y, Tendsto (fun m => f m y) atTop (𝓝 (F y))) {V : ℕ → Finset Z4}
    (hV : ∀ x, ∀ᶠ m in atTop, x ∈ V m) {c : ℝ≥0∞} (hc : c < ∑' y, F y) : ∀ᶠ m in atTop, c < ∑ y ∈ V m, f m y := by
  rw [_root_.tsum_eq_iSup_sum] at hc
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 hc
  have t : Tendsto (fun m => ∑ y ∈ s, f m y) atTop (𝓝 (∑ y ∈ s, F y)) := tendsto_finsetSum s fun y _ => h y
  have e : ∀ᶠ m in atTop, ∀ y ∈ s, y ∈ V m := (eventually_all_finset s).2 fun y _ => hV y
  filter_upwards [t.eventually_const_lt hs, e] with m h1 h2
  exact h1.trans_le (sum_le_sum_of_subset fun y hy => h2 y hy)

/-- If the finite systems obey a bound eventually, the infinite one does. -/
lemma WI_le {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} {a : ℝ} {B : ℝ≥0∞} {V : ℕ → Finset Z4} {u : ℕ → Z4 → Z4 → Z4 → Z4 → ℝ≥0∞}
    (hV : ∀ x, ∀ᶠ m in atTop, x ∈ V m) (hu : ∀ x y z t, Tendsto (fun m => u m x y z t) atTop (𝓝 (U x y z t)))
    (h : ∀ᶠ m in atTop, ∑ x : V m, ∑ y : V m, ∑ z : V m, ∑ t : V m,
      ((omw a x : ℝ≥0) : ℝ≥0∞) * omw a y * omw a z * omw a t * u m x y z t ≤ B) : WI U a ≤ B := by
  classical
  rw [WI, _root_.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have t : Tendsto (fun m => ∑ q ∈ s, (omw a q.1 : ℝ≥0∞) * omw a q.2.1 * omw a q.2.2.1 * omw a q.2.2.2 * u m q.1 q.2.1 q.2.2.1 q.2.2.2) atTop
      (𝓝 (∑ q ∈ s, (omw a q.1 : ℝ≥0∞) * omw a q.2.1 * omw a q.2.2.1 * omw a q.2.2.2 * U q.1 q.2.1 q.2.2.1 q.2.2.2)) :=
    tendsto_finsetSum s fun q _ => ENNReal.Tendsto.const_mul (hu _ _ _ _) (Or.inr (by finiteness))
  have e : ∀ᶠ m in atTop, ∀ q ∈ s, q.1 ∈ V m ∧ q.2.1 ∈ V m ∧ q.2.2.1 ∈ V m ∧ q.2.2.2 ∈ V m :=
    (eventually_all_finset s).2 fun q _ => (hV _).and ((hV _).and ((hV _).and (hV _)))
  refine le_of_tendsto t ?_
  filter_upwards [h, e] with m h1 h2
  refine le_trans ?_ h1
  have sub : s ⊆ V m ×ˢ V m ×ˢ V m ×ˢ V m := fun q hq => by simp only [mem_product]; exact h2 q hq
  refine (sum_le_sum_of_subset sub).trans_eq ?_
  simp only [sum_product]
  rw [← sum_coe_sort (V m)]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort (V m)]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_coe_sort (V m)]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_coe_sort (V m)]

lemma HI_top {G : Z4 → Z4 → ℝ≥0∞} {a : ℝ} {x : Z4} (h : HI G a x ≠ ∞) (y : Z4) : G x y ≠ ∞ := fun k => by
  refine h (_root_.tsum_eq_top_of_eq_top ⟨y, ?_⟩)
  rw [k]
  refine ENNReal.top_mul ?_
  have : 0 < omw a y := by have := Om_pos a y; exact (by positivity : (0 : ℝ) < Om a y ^ 3)
  exact_mod_cast this.ne'

/-- The set of good origins, and the sum over the others. -/
lemma bad_sum {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) {R : ℝ} (hR : 1 ≤ R) {N : ℕ} (hN : R ≤ a * (N + 1)) (B : Finset Z4) {V : Finset Z4} {U : Finset V}
    (hU : ∀ u : V, nrm (u : Z4) ≤ N → (u : Z4) ∉ B → u ∈ U) :
    a ^ 4 * ∑ u ∈ Uᶜ, Om a (u : Z4) ^ 4 ≤ 256000 / √R + 16 * a ^ 4 * B.card := by
  classical
  set s := Uᶜ.map (Function.Embedding.subtype _) with hs
  have e : ∑ u ∈ Uᶜ, Om a (u : Z4) ^ 4 = ∑ u ∈ s, Om a u ^ 4 := by rw [hs, sum_map]; rfl
  have sub : s ⊆ (s.filter fun u => N < nrm u) ∪ B := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
    rw [mem_union, mem_filter]
    by_cases k : nrm (u : Z4) ≤ N
    · refine Or.inr ?_
      by_contra k2
      exact mem_compl.1 hu (hU u k k2)
    · exact Or.inl ⟨hx, not_le.1 k⟩
  have t := tail_Om ha h1 hR (s.filter fun u => N < nrm u) fun x hx => by
    have h : N + 1 ≤ nrm x := (mem_filter.1 hx).2
    have : ((N : ℝ) + 1) ≤ nrm x := by exact_mod_cast h
    exact hN.trans (mul_le_mul_of_nonneg_left this ha.le)
  have p : ∀ x : Z4, 0 ≤ Om a x ^ 4 := fun x => by have := Om_pos a x; positivity
  have b1 : ∑ u ∈ s.filter fun u => N < nrm u, Om a u ^ 4 ≤ 2 * ∑ u ∈ s.filter fun u => N < nrm u, Om a u ^ 3 := by
    rw [mul_sum]; exact sum_le_sum fun x _ => (Om_pows a x).1
  have b2 : ∑ u ∈ B, Om a u ^ 4 ≤ 16 * B.card := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ => (pow_le_pow_left₀ (Om_pos a x).le (Om_two a x) 4).trans_eq (by norm_num)
  have a4 : 0 ≤ a ^ 4 := by positivity
  rw [e]
  calc _ ≤ a ^ 4 * (2 * ∑ u ∈ s.filter (fun u => N < nrm u), Om a u ^ 3 + 16 * B.card) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub fun x _ _ => p x).trans ((sum_union_le p).trans (add_le_add b1 b2))) a4
    _ = 2 * (a ^ 4 * ∑ u ∈ s.filter (fun u => N < nrm u), Om a u ^ 3) + 16 * a ^ 4 * B.card := by ring
    _ ≤ 2 * (128000 / √R) + 16 * a ^ 4 * B.card := by linarith
    _ = _ := by ring

/-- **The bound on `W` for one spacing.** -/
theorem one_spacing {C₁ c₂ P c₀ c₅ c₆ : ℝ} (h6 : 0 ≤ c₆) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {J : ℝ≥0} {G : Z4 → Z4 → ℝ≥0∞} {U : Z4 → Z4 → Z4 → Z4 → ℝ≥0∞} {G₀ : Z4 → ℝ} {a η T lo R : ℝ} {L N : ℕ}
      (_ : Approx J G U) (_ : Crit G₀ J P c₀ c₅ c₆) (_ : 0 ≤ C₁) (_ : 0 < c₂) (_ : ∀ v, 0 < G₀ v)
      (_ : ∀ v, v ≠ 0 → J * G₀ v ≤ C₁ / (nrm v : ℝ) ^ 2) (_ : J * G₀ 0 ≤ C₁) (_ : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * G₀ v)
      (_ : 0 < a) (_ : a ≤ 1) (_ : 32 ≤ L) (_ : 0 < η) (_ : η ≤ 1 / 2) (_ : η ≤ 1 / Real.log L)
      (_ : ∀ x y, nrm (x - y) ≤ 2 * L → |(G x y).toReal / G₀ (x - y) - 1| ≤ η / 2)
      (_ : ∀ x, HI G a x ≠ ∞) (_ : ∀ x, 0 < (HI G a x).toReal) (_ : 0 ≤ T) (_ : ∀ x, a ^ 2 * J * (HI G a x).toReal ≤ T * Om a x)
      (_ : ∀ x, nrm x ≤ N + L → lo ≤ a ^ 2 * J * (HI G a x).toReal) (_ : a ^ 2 * (16 * C₁ * (2 * L + 1) ^ 4) ≤ η / 16 * lo)
      (_ : 1 ≤ R) (_ : R ≤ a * (N + 1)),
      ENNReal.ofReal (a ^ 12 * J ^ 2) * WI U a ≤ ENNReal.ofReal (C * (81 * (2 * T) ^ 4 * (256000 / √R
          + 16 * a ^ 4 * (Bad (fun x => (HI G a x).toReal) (η / 8) L N).card + ((bub G₀ 0 / bub G₀ L) ^ c + η) * 80000)
          + 8640000 * a ^ 2 * (2 * T) ^ 3 + 1280000 * a ^ 4 * (2 * T) ^ 2)) := by
  classical
  obtain ⟨C, c, hC, hc, tb⟩ := tree_bound (C₁ := C₁) (c₂ := c₂) (P := P) (c₀ := c₀) (c₅ := c₅) h6
  refine ⟨C, c, hC, hc, ?_⟩
  intro J G U G₀ a η T lo R L N hA R0 C0 c0 G0 C1 C1' C2 ha ha1 hL η0 η1 hη flat fin pos hT hR hlo hsm hR1 hN
  obtain ⟨V, g, u, V1, V2, V3, V4, V5⟩ := hA
  set f : Z4 → ℝ := fun x => (HI G a x).toReal with hf
  have J0 : 0 < J := pos_iff_ne_zero.2 fun h => by have := R0.C10; rw [h] at this; norm_num at this
  have J0' : (0 : ℝ) < J := J0
  have bL : 0 ≤ bub G₀ 0 / bub G₀ L := div_nonneg (bub_nonneg _) (bub_nonneg _)
  set E := (bub G₀ 0 / bub G₀ L) ^ c + η with hE
  have E0 : 0 ≤ E := by positivity
  set B := C * (81 * (2 * T) ^ 4 * (256000 / √R + 16 * a ^ 4 * (Bad f (η / 8) L N).card + E * 80000)
          + 8640000 * a ^ 2 * (2 * T) ^ 3 + 1280000 * a ^ 4 * (2 * T) ^ 2) with hB
  have Gt : ∀ x y, G x y ≠ ∞ := fun x y => HI_top (fin x) y
  have gt : ∀ m x y, g m x y ≠ ∞ := fun m x y => ne_top_of_le_ne_top (Gt x y) (V3 m x y)
  -- the finite sums of the responses
  set hm : ℕ → Z4 → ℝ≥0∞ := fun m x => ∑ y ∈ V m, g m x y * omw a y with hhm
  have hm_le : ∀ m x, hm m x ≤ HI G a x := fun m x => (sum_le_sum fun y _ => mul_le_mul_left (V3 m x y) _).trans (_root_.sum_le_tsum _)
  have hm_t : ∀ m x, hm m x ≠ ∞ := fun m x => ne_top_of_le_ne_top (fin x) (hm_le m x)
  have ev1 : ∀ᶠ m in atTop, ∀ x ∈ zb (N + L), x ∈ V m := (eventually_all_finset _).2 fun x _ => V1 x
  have ev2 : ∀ᶠ m in atTop, ∀ x ∈ zb (N + L), ENNReal.ofReal ((1 - η / 8) * f x) < hm m x := (eventually_all_finset _).2 fun x _ => by
    refine lim_below (f := fun m y => g m x y * omw a y) (F := fun y => G x y * omw a y) (fun y => ENNReal.Tendsto.mul_const (V4 x y) (Or.inr ENNReal.coe_ne_top)) V1 ?_
    change _ < HI G a x
    rw [← ENNReal.ofReal_toReal (fin x)]
    exact (ENNReal.ofReal_lt_ofReal_iff (pos x)).2 (by have := pos x; change _ < f x; nlinarith [mul_pos η0 (pos x)])
  have ev3 : ∀ᶠ m in atTop, ∀ x ∈ zb (N + L), ∀ y ∈ zb (N + L), nrm (x - y) ≤ 2 * L → |(g m x y).toReal / G₀ (x - y) - 1| < η :=
    (eventually_all_finset _).2 fun x _ => (eventually_all_finset _).2 fun y _ => by
      by_cases k : nrm (x - y) ≤ 2 * L
      · have t : Tendsto (fun m => |(g m x y).toReal / G₀ (x - y) - 1|) atTop (𝓝 |(G x y).toReal / G₀ (x - y) - 1|) :=
          ((((ENNReal.tendsto_toReal (Gt x y)).comp (V4 x y)).div_const _).sub_const 1).abs
        exact (t.eventually_lt_const (lt_of_le_of_lt (flat x y k) (by linarith))).mono fun m h _ => h
      · exact Eventually.of_forall fun m h => absurd h k
  suffices h : WI U a ≤ (ENNReal.ofReal (a ^ 12 * J ^ 2))⁻¹ * ENNReal.ofReal B by
    have p0 : ENNReal.ofReal (a ^ 12 * J ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← mul_assoc, ENNReal.mul_inv_cancel p0 ENNReal.ofReal_ne_top, one_mul]
  refine WI_le V1 V5 ?_
  filter_upwards [ev1, ev2, ev3] with m e1 e2 e3
  obtain ⟨b, K, Q, k1, k2, k3, k4⟩ := V2 m
  -- the limit of the block size
  have w4 : Tendsto (fun k => W4 (K k) (Q k) fun y : V m => omw a y) atTop (𝓝 (∑ x : V m, ∑ y : V m, ∑ z : V m, ∑ t : V m,
      ((omw a x : ℝ≥0) : ℝ≥0∞) * omw a y * omw a z * omw a t * u m x y z t)) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => tendsto_finsetSum _ fun z _ => tendsto_finsetSum _ fun t _ =>
      ENNReal.Tendsto.const_mul (k4 x y z t) (Or.inr (by finiteness))
  have hh_lim : ∀ x : V m, Tendsto (fun k => hV (K k) (Q k) a x) atTop (𝓝 (hm m x).toReal) := fun x => by
    refine (ENNReal.tendsto_toReal (hm_t m x)).comp ?_
    have : hm m x = ∑ y : V m, g m x y * omw a y := (sum_coe_sort (V m) fun y => g m x y * omw a y).symm
    rw [this]
    exact tendsto_finsetSum _ fun y _ => ENNReal.Tendsto.mul_const (k3 x y) (Or.inr ENNReal.coe_ne_top)
  have hmf : ∀ x, (hm m x).toReal ≤ f x := fun x => ENNReal.toReal_mono (fin x) (hm_le m x)
  have f1 : ∀ᶠ k in atTop, ∀ x : V m, nrm (x : Z4) ≤ N + L → (1 - η / 8) * f x < hV (K k) (Q k) a x := eventually_all.2 fun x => by
    by_cases q : nrm (x : Z4) ≤ N + L
    · have h := e2 x (mem_zb.2 q)
      rw [ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg (by linarith) (pos x).le) (hm_t m x)] at h
      exact ((hh_lim x).eventually_const_lt h).mono fun k h _ => h
    · exact Eventually.of_forall fun k h => absurd h q
  have f2 : ∀ᶠ k in atTop, ∀ x : V m, hV (K k) (Q k) a x < (1 + η / 8) * f x := eventually_all.2 fun x =>
    (hh_lim x).eventually_lt_const ((hmf x).trans_lt (by have := pos x; change f x < _; nlinarith [mul_pos η0 (pos x)]))
  have f3 : ∀ᶠ k in atTop, ∀ x y : V m, nrm (x : Z4) ≤ N + L → nrm (y : Z4) ≤ N + L → nrm ((x : Z4) - y) ≤ 2 * L →
      |(GG (K k) (Q k) x y).toReal / G₀ (x - y) - 1| < η := eventually_all.2 fun x => eventually_all.2 fun y => by
    by_cases q : nrm (x : Z4) ≤ N + L ∧ nrm (y : Z4) ≤ N + L ∧ nrm ((x : Z4) - y) ≤ 2 * L
    · have t : Tendsto (fun k => |(GG (K k) (Q k) x y).toReal / G₀ (x - y) - 1|) atTop (𝓝 |(g m x y).toReal / G₀ (x - y) - 1|) :=
        ((((ENNReal.tendsto_toReal (gt m x y)).comp (k3 x y)).div_const _).sub_const 1).abs
      exact (t.eventually_lt_const (e3 x (mem_zb.2 q.1) y (mem_zb.2 q.2.1) q.2.2)).mono fun k h _ _ _ => h
    · exact Eventually.of_forall fun k h1 h2 h3 => absurd ⟨h1, h2, h3⟩ q
  refine le_of_tendsto w4 ?_
  filter_upwards [f1, f2, f3] with k g1 g2 g3
  -- the finite system
  set Ug : Finset (V m) := univ.filter fun u => nrm (u : Z4) ≤ N ∧ (u : Z4) ∉ Bad f (η / 8) L N with hUg
  have good : ∀ u ∈ Ug, GoodAt (K k) (Q k) J (fun v : V m => (v : Z4)) G₀ L η C₁ c₂ (fun y : V m => omw a y) u := fun u hu => by
    obtain ⟨-, u1, u2⟩ := mem_filter.1 hu
    refine good_at η0 η1 J0 C0 c0 C1 C1' G0 C2 (fun x hx => e1 x hx) u1 (fun x y a b c => (g3 x y a b c).le) (f := f) (fun x _ => pos x)
      (fun x hx => ⟨(g1 x hx).le, (g2 x).le⟩) (fun x hx => ?_) fun x v hx hv => ?_
    · have h1 := (g1 x hx).le
      have h2 := hlo x hx
      have h3 : f x / 2 ≤ hV (K k) (Q k) a x := le_trans (by have := pos x; change f x / 2 ≤ (1 - η / 8) * f x; nlinarith [pos x]) h1
      rw [div_le_iff₀ J0']
      have a2 : 0 < a ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ a2
      calc a ^ 2 * (16 * C₁ * (2 * (L : ℝ) + 1) ^ 4) ≤ η / 16 * lo := hsm
        _ ≤ η / 16 * (a ^ 2 * J * f x) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = a ^ 2 * (η / 8 * (f x / 2) * J) := by ring
        _ ≤ _ := by gcongr
    · by_contra q
      exact u2 (mem_filter.2 ⟨mem_zb.2 u1, x, v, hx, hv, not_le.1 q⟩)
  have Uc := bad_sum ha ha1 hR1 hN (Bad f (η / 8) L N) (V := V m) (U := Ug) fun u a b => mem_filter.2 ⟨mem_univ _, a, b⟩
  have tr := tree_R (K := K k) (Q := Q k) (J := J) ha ha1 J0 hC.le E0 (by linarith : (0 : ℝ) ≤ 2 * T) Ug (fun x => by
    have h1 := (g2 x).le
    have h2 := hR x
    have h3 : hV (K k) (Q k) a x ≤ 2 * f x := h1.trans (by have := pos x; change (1 + η / 8) * f x ≤ 2 * f x; nlinarith [pos x])
    calc a ^ 2 * J * hV (K k) (Q k) a x ≤ a ^ 2 * J * (2 * f x) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * (a ^ 2 * J * f x) := by ring
      _ ≤ 2 * (T * Om a (x : Z4)) := by linarith
      _ = _ := by ring) (tb (k1 k) (by convert k2 k) Subtype.val_injective R0 hL hη (fun y : V m => omw a y) Ug good)
  have p0 : ENNReal.ofReal (a ^ 12 * J ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have tr2 := tr.trans (ENNReal.ofReal_le_ofReal (q := B) (by
    rw [hB]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add Uc le_rfl) (by positivity)) le_rfl) le_rfl) hC.le))
  calc _ = (ENNReal.ofReal (a ^ 12 * J ^ 2))⁻¹ * (ENNReal.ofReal (a ^ 12 * J ^ 2) * W4 (K k) (Q k) fun y : V m => omw a y) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel p0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right tr2 _

end DSTriviality.Current
