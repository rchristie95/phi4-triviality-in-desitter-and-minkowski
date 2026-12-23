import DSTriviality.IsingCur

/-!
# The Ising bond model on the sphere

Spins `±1` on `ℤ⁴` with couplings `J (1 + (t/8) a² Ω(x) Ω(y))` between neighbours and free boundary.  For this model the set-up hypotheses of
`w_tendsto` are proved: the approximation by finite systems (`bond_approx`), Griffiths' inequality `G ≥ G₀` (`bond_griff`), and the
monotonicity of the response (`bond_mono`).  What remains is (R), (C1) to (C6), the convergence to the flat model, and `t a² ≤ 2`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Current

open Spin (Om Om_pos gInf gV g4Inf g4V cpl ising ising_law)

/-- The couplings `J (1 + (t/8) a² Ω(x) Ω(y))` of the bond model. -/
noncomputable def bond (J : ℝ≥0) (t a : ℝ) : Z4 → Z4 → ℝ := cpl J (t * a ^ 2 / 8) (Om a) fun _ => 0

/-- The two-point function of the Ising bond model in infinite volume. -/
noncomputable def isG (J : ℝ≥0) (t a : ℝ) : Z4 → Z4 → ℝ≥0∞ := gInf (ising 1) (bond J t a)

/-- `-U₄` of the Ising bond model in infinite volume. -/
noncomputable def isU (J : ℝ≥0) (t a : ℝ) (x y z w : Z4) : ℝ≥0∞ :=
  isG J t a x y * isG J t a z w + isG J t a x z * isG J t a y w + isG J t a x w * isG J t a y z - g4Inf (ising 1) (bond J t a) x y z w

/-- The two-point function `G₀` of the flat Ising model with coupling `J`. -/
noncomputable def isG0 (J : ℝ≥0) (v : Z4) : ℝ := (isG J 0 1 v 0).toReal

variable {J : ℝ≥0} {t a : ℝ}

lemma nn_iff (x y : Z4) : Spin.nn x y ↔ nn x y := by
  constructor
  · rintro ⟨j, h, k⟩
    refine ⟨j, decide (y j - x j = 1), ?_⟩
    funext l
    by_cases e : l = j
    · subst e
      rw [Function.update_self]
      rcases h with h | h
      · have : ¬ y l - x l = 1 := by omega
        simp only [this, decide_false, Bool.false_eq_true, ite_false]; omega
      · simp only [h, decide_true, ite_true]; omega
    · rw [Function.update_of_ne e, k l e]
  · rintro ⟨i, e, rfl⟩
    refine ⟨i, ?_, fun l hl => (Function.update_of_ne hl _ _).symm⟩
    rw [Function.update_self]
    cases e
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

lemma bond_nonneg (ht : 0 ≤ t) (x y : Z4) : 0 ≤ bond J t a x y := by
  unfold bond cpl
  have := Om_pos a x
  have := Om_pos a y
  split_ifs <;> positivity

lemma bond_symm (x y : Z4) : bond J t a x y = bond J t a y x := Spin.cpl_symm x y

lemma bond_diag (x : Z4) : bond J t a x x = 0 := by simp [bond, cpl, Spin.nn_ne]

lemma bond_far {x y : Z4} (h : ¬ nn x y) : bond J t a x y = 0 := by
  unfold bond cpl; rw [ite_eq_right (mt (nn_iff x y).1 h)]; simp

lemma bond_le (ht : 0 ≤ t) (h2 : t * a ^ 2 ≤ 2) (x y : Z4) : bond J t a x y ≤ 2 * J := by
  have J0 : (0 : ℝ) ≤ J := J.2
  have q := Om_pos a y
  have r : Om a x * Om a y ≤ 4 := (mul_le_mul (Om_two a x) (Om_two a y) q.le (by norm_num)).trans_eq (by norm_num)
  have s0 : 0 ≤ t * a ^ 2 / 8 := by positivity
  have k : t * a ^ 2 / 8 * (Om a x * Om a y) ≤ 1 := (mul_le_mul_of_nonneg_left r s0).trans (by linarith)
  unfold bond cpl
  split_ifs
  · nlinarith
  · nlinarith
  · linarith
  · linarith

/-- The couplings as a function on the edges of a finite system with one spin at each site. -/
noncomputable def bondK (J : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) (V : Finset Z4) : Sym2 (V × Fin 1) → ℝ≥0 :=
  Sym2.lift ⟨fun p q => ⟨bond J t a p.1 q.1, bond_nonneg ht _ _⟩, fun p q => NNReal.eq (bond_symm _ _)⟩

lemma bondK_coe (ht : 0 ≤ t) (V : Finset Z4) (p q : V × Fin 1) : ((bondK J ht a V s(p, q) : ℝ≥0) : ℝ) = bond J t a p.1 q.1 := rfl

lemma bondK_diag (ht : 0 ≤ t) (V : Finset Z4) (p : V × Fin 1) : bondK J ht a V s(p, p) = 0 := NNReal.eq (bond_diag _)

lemma sg_one (V : Finset Z4) (f : (V → ℝ) → ℝ) :
    Spin.ev (ising 1) (fun p q : V × Fin 1 => bond J t a p.1 q.1) (fun φ => f fun x => φ (x, 0)) = Spin.ev (ising 1) (fun x y : V => bond J t a x y) f :=
  Spin.ev_equiv (ising_law 1) (Equiv.prodUnique V (Fin 1)).symm (fun p q : V × Fin 1 => bond J t a p.1 q.1) f

lemma cr_two (ht : 0 ≤ t) (V : Finset Z4) (x y : V) :
    cr (bondK J ht a V) (dl (x, 0) + dl (y, 0)) = ENNReal.ofReal (gV (ising 1) (bond J t a) V x y) := by
  rw [cr_ising (bondK J ht a V) (bondK_diag ht V) _ (f := fun φ => φ (x, 0) * φ (y, 0)) (by fun_prop) fun s => by rw [chi_add, chi_dl, chi_dl]]
  congr 1
  unfold gV
  rw [dite_eq_left ⟨x.2, y.2⟩]
  exact sg_one V fun φ => φ x * φ y

lemma cr_four (ht : 0 ≤ t) (V : Finset Z4) (x y z w : V) :
    cr (bondK J ht a V) (dl (x, 0) + dl (y, 0) + (dl (z, 0) + dl (w, 0))) = ENNReal.ofReal (g4V (ising 1) (bond J t a) V x y z w) := by
  rw [cr_ising (bondK J ht a V) (bondK_diag ht V) _ (f := fun φ => φ (x, 0) * φ (y, 0) * (φ (z, 0) * φ (w, 0))) (by fun_prop)
    fun s => by rw [chi_add, chi_add, chi_add, chi_dl, chi_dl, chi_dl, chi_dl]]
  congr 1
  unfold g4V
  rw [dite_eq_left ⟨⟨x.2, y.2⟩, z.2, w.2⟩]
  exact sg_one V fun φ => φ x * φ y * (φ z * φ w)

lemma GG_one {V : Finset Z4} (K : Sym2 (V × Fin 1) → ℝ≥0) (x y : V) : GG K 1 x y = cr K (dl (x, 0) + dl (y, 0)) := by
  simp [GG]

lemma U4B_one {V : Finset Z4} (K : Sym2 (V × Fin 1) → ℝ≥0) (x y z w : V) : U4B K 1 x y z w = u4 K (x, 0) (y, 0) (z, 0) (w, 0) := by
  simp [U4B]

/-- `-U₄` in the finite set `V`. -/
noncomputable def isUV (J : ℝ≥0) (t a : ℝ) (V : Finset Z4) (x y z w : Z4) : ℝ≥0∞ :=
  ENNReal.ofReal (gV (ising 1) (bond J t a) V x y) * ENNReal.ofReal (gV (ising 1) (bond J t a) V z w)
    + ENNReal.ofReal (gV (ising 1) (bond J t a) V x z) * ENNReal.ofReal (gV (ising 1) (bond J t a) V y w)
    + ENNReal.ofReal (gV (ising 1) (bond J t a) V x w) * ENNReal.ofReal (gV (ising 1) (bond J t a) V y z)
    - ENNReal.ofReal (g4V (ising 1) (bond J t a) V x y z w)

/-- A finite Ising system is a system of blocks with one spin. -/
lemma bond_block (ht : 0 ≤ t) (h2 : t * a ^ 2 ≤ 2) (V : Finset Z4) :
    BlockLim V J (fun x y => ENNReal.ofReal (gV (ising 1) (bond J t a) V x y)) (isUV J t a V) := by
  refine ⟨fun _ => 1, fun _ => bondK J ht a V, fun _ => 1, fun _ π x i y j => ?_, fun _ x y i j _ => ⟨fun _ => ?_, fun h => ?_⟩, fun x y => ?_, fun x y z w => ?_⟩
  · rw [Subsingleton.elim (π x i) i, Subsingleton.elim (π y j) j]
  · have := bond_le (J := J) ht h2 x y
    have e : ((2 * J * 1 ^ 2 : ℝ≥0) : ℝ) = 2 * J := by push_cast; ring
    rw [← NNReal.coe_le_coe, e, bondK_coe]; exact this
  · exact NNReal.eq (bond_far h)
  · simp only [GG_one, cr_two]; exact tendsto_const_nhds
  · simp only [U4B_one, u4, cr_two, cr_four]; exact tendsto_const_nhds

lemma gV_le_one (ht : 0 ≤ t) (V : Finset Z4) (x y : Z4) : ENNReal.ofReal (gV (ising 1) (bond J t a) V x y) ≤ 1 := by
  by_cases h : x ∈ V ∧ y ∈ V
  · exact (cr_two (J := J) (a := a) ht V ⟨x, h.1⟩ ⟨y, h.2⟩).symm.trans_le (cr_le_one _ _)
  · unfold gV; rw [dite_eq_right h]; simp

lemma g4V_le_one (ht : 0 ≤ t) (V : Finset Z4) (x y z w : Z4) : ENNReal.ofReal (g4V (ising 1) (bond J t a) V x y z w) ≤ 1 := by
  by_cases h : (x ∈ V ∧ y ∈ V) ∧ z ∈ V ∧ w ∈ V
  · exact (cr_four (J := J) (a := a) ht V ⟨x, h.1.1⟩ ⟨y, h.1.2⟩ ⟨z, h.2.1⟩ ⟨w, h.2.2⟩).symm.trans_le (cr_le_one _ _)
  · unfold g4V; rw [dite_eq_right h]; simp

lemma isG_le_one (ht : 0 ≤ t) (x y : Z4) : isG J t a x y ≤ 1 := iSup_le fun V => gV_le_one ht V x y

lemma zb_mono {m n : ℕ} (h : m ≤ n) : zb m ⊆ zb n := fun _ hv => mem_zb.2 ((mem_zb.1 hv).trans h)

/-- A supremum over finite sets is a limit along boxes. -/
lemma lim_boxes {f : Finset Z4 → ℝ≥0∞} (hf : Monotone f) : Tendsto (fun m => f (zb m)) atTop (𝓝 (⨆ V, f V)) := by
  have h := tendsto_atTop_iSup (f := fun m => f (zb m)) fun m n h => hf (zb_mono h)
  have e : ⨆ m, f (zb m) = ⨆ V, f V := le_antisymm (iSup_le fun m => le_iSup f _) (iSup_le fun V =>
    (hf fun x hx => mem_zb.2 (le_sup (f := nrm) hx)).trans (le_iSup (fun m => f (zb m)) (V.sup nrm)))
  rwa [e] at h

lemma isG_lim (ht : 0 ≤ t) (x y : Z4) : Tendsto (fun m => ENNReal.ofReal (gV (ising 1) (bond J t a) (zb m) x y)) atTop (𝓝 (isG J t a x y)) :=
  lim_boxes fun _ _ h => ENNReal.ofReal_le_ofReal (Spin.gV_mono (ising_law 1) (bond_nonneg ht) h x y)

lemma is4_lim (ht : 0 ≤ t) (x y z w : Z4) :
    Tendsto (fun m => ENNReal.ofReal (g4V (ising 1) (bond J t a) (zb m) x y z w)) atTop (𝓝 (g4Inf (ising 1) (bond J t a) x y z w)) :=
  lim_boxes fun _ _ h => ENNReal.ofReal_le_ofReal (Spin.g4V_mono (ising_law 1) (bond_nonneg ht) h x y z w)

lemma isU_lim (ht : 0 ≤ t) (x y z w : Z4) : Tendsto (fun m => isUV J t a (zb m) x y z w) atTop (𝓝 (isU J t a x y z w)) := by
  have T := fun x y => ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one (J := J) (a := a) ht x y)
  have m := fun x y z w => ENNReal.Tendsto.mul (isG_lim (J := J) (a := a) ht x y) (Or.inr (T z w)) (isG_lim ht z w) (Or.inr (T x y))
  exact ENNReal.Tendsto.sub (((m x y z w).add (m x z y w)).add (m x w y z)) (is4_lim ht x y z w)
    (Or.inl (by have := T x y; have := T z w; have := T x z; have := T y w; have := T x w; have := T y z; finiteness))

/-- **The approximation.** -/
theorem bond_approx (ht : 0 ≤ t) (h2 : t * a ^ 2 ≤ 2) : Approx J (isG J t a) (isU J t a) :=
  ⟨zb, fun m x y => ENNReal.ofReal (gV (ising 1) (bond J t a) (zb m) x y), fun m => isUV J t a (zb m),
    fun x => (eventually_ge_atTop (nrm x)).mono fun _ h => mem_zb.2 h, fun m => bond_block ht h2 (zb m),
    fun m x y => le_iSup (fun V => ENNReal.ofReal (gV (ising 1) (bond J t a) V x y)) (zb m), isG_lim ht, isU_lim ht⟩

lemma bond_zero (b : ℝ) (x y : Z4) : bond J 0 b x y = bond J 0 1 x y := by simp [bond, cpl]

lemma isG_zero (b : ℝ) : isG J 0 b = isG J 0 1 := by
  unfold isG; congr 1; ext x y; exact bond_zero b x y

/-- The flat model is translation invariant. -/
lemma isG_shift (x y : Z4) : isG J 0 1 (x - y) 0 = isG J 0 1 x y := by
  have nt : ∀ u v : Z4, Spin.nn (u + -y) (v + -y) ↔ Spin.nn u v := fun u v => by simp [Spin.nn]
  have h := Spin.gInf_equiv (ising_law 1) (K := bond J 0 1) (Equiv.addRight (-y)) (fun u v => by
    unfold bond cpl
    by_cases k : Spin.nn u v
    · rw [ite_eq_left k, ite_eq_left (c := Spin.nn (Equiv.addRight (-y) u) (Equiv.addRight (-y) v)) ((nt u v).2 k)]; simp
    · rw [ite_eq_right k, ite_eq_right (c := Spin.nn (Equiv.addRight (-y) u) (Equiv.addRight (-y) v)) (mt (nt u v).1 k)]; simp) x y
  simpa [isG, sub_eq_add_neg] using h

lemma flat_is (x y : Z4) : flat (isG0 J) x y = isG J 0 1 x y := by
  unfold flat isG0
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (isG_le_one le_rfl _ _)), isG_shift]

/-- **Griffiths' inequality** `G ≥ G₀`. -/
theorem bond_griff (ht : 0 ≤ t) (x y : Z4) : flat (isG0 J) x y ≤ isG J t a x y := by
  rw [flat_is, ← isG_zero a]
  refine Spin.gInf_le (ising_law 1) (bond_nonneg le_rfl) (fun u v => ?_) x y
  have J0 : (0 : ℝ) ≤ J := J.2
  have := Om_pos a u
  have := Om_pos a v
  unfold bond cpl
  gcongr ?_ + _
  split_ifs
  · gcongr
  · exact le_rfl

lemma HI_resp (x : Z4) : HI (isG J t a) a x = Spin.resp (ising 1) (bond J t a) (fun x => Om a x * (Om a x * Om a x)) x := by
  unfold HI Spin.resp isG
  refine tsum_congr fun y => ?_
  rw [omw_enn, mul_comm]; congr 2; ring

/-- The response is even in each coordinate. -/
lemma HI_flip (i : Fin 4) (x : Z4) : HI (isG J t a) a (Spin.refl i 0 x) = HI (isG J t a) a x := by
  set σ : Z4 ≃ Z4 := ⟨Spin.refl i 0, Spin.refl i 0, Spin.refl_refl i 0, Spin.refl_refl i 0⟩ with hσ
  have o : ∀ x : Z4, Om a (σ x) = Om a x := fun x => by
    unfold Om
    congr 3
    refine sum_congr rfl fun l _ => ?_
    by_cases h : l = i
    · subst h
      change ((Spin.refl l 0 x l : ℤ) : ℝ) ^ 2 = _
      rw [Spin.refl_same]; push_cast; ring
    · change ((Spin.refl i 0 x l : ℤ) : ℝ) ^ 2 = _
      rw [Spin.refl_other h]
  have n : ∀ u v : Z4, Spin.nn (σ u) (σ v) ↔ Spin.nn u v := fun u v =>
    ⟨fun h => by have := Spin.nn_refl i 0 _ _ h; change Spin.nn (Spin.refl i 0 (Spin.refl i 0 u)) (Spin.refl i 0 (Spin.refl i 0 v)) at this; rwa [Spin.refl_refl, Spin.refl_refl] at this, Spin.nn_refl i 0 u v⟩
  have g : ∀ u v, isG J t a (σ u) (σ v) = isG J t a u v := fun u v => Spin.gInf_equiv (ising_law 1) σ (fun u v => by
    unfold bond cpl; simp only [o, ite_self, add_zero]
    by_cases k : Spin.nn u v
    · rw [ite_eq_left k, ite_eq_left ((n u v).2 k)]
    · rw [ite_eq_right k, ite_eq_right (mt (n u v).1 k)]) u v
  change HI (isG J t a) a (σ x) = _
  unfold HI
  rw [← Equiv.tsum_eq σ]
  refine tsum_congr fun y => ?_
  rw [g, omw_enn, omw_enn, o]

/-- **The response does not increase if some `|x_i|` increase** (`lem:mono`). -/
theorem bond_mono (ht : 0 ≤ t) (x y : Z4) (h : ∀ i, |x i| ≤ |y i|) : HI (isG J t a) a y ≤ HI (isG J t a) a x := by
  have J0 : (0 : ℝ) ≤ J := J.2
  -- one coordinate
  have one : ∀ (i : Fin 4) (u v : Z4), |u i| ≤ |v i| → (∀ l, l ≠ i → u l = v l) → HI (isG J t a) a v ≤ HI (isG J t a) a u := fun i u v hi ho => by
    rcases hi.lt_or_eq with k | k
    · rw [HI_resp, HI_resp]
      have := Spin.resp_sphere (ising_law 1) (J := (J : ℝ)) (s := t * a ^ 2 / 8) (c := 0) (a := a) J0 (by positivity) le_rfl k ho
      simp only [zero_mul] at this
      exact this
    · rcases abs_eq_abs.1 k with e | e
      · have : u = v := funext fun l => by
          by_cases q : l = i
          · rw [q]; exact e
          · exact ho l q
        rw [this]
      · have : v = Spin.refl i 0 u := funext fun l => by
          by_cases q : l = i
          · rw [q, Spin.refl_same]; omega
          · rw [Spin.refl_other q]; exact (ho l q).symm
        rw [this, HI_flip]
  -- one after the other
  have all : ∀ s : Finset (Fin 4), HI (isG J t a) a (fun l => if l ∈ s then y l else x l) ≤ HI (isG J t a) a x := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine (one i (fun l => if l ∈ s then y l else x l) _ ?_ fun l hl => ?_).trans ih
      · simp only [hi, ite_false, mem_insert_self, ite_true]; exact h i
      · simp only [mem_insert, hl, false_or]
  simpa using all univ

/-- What is assumed for the Ising bond model at one spacing: (R), the citations (C1) to (C6) for the flat Ising model with coupling `J`,
and `0 ≤ t a² ≤ 2`. -/
structure IsingInp (C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ) (Sig : ℝ≥0) (a : ℝ) (J : ℝ≥0) (t : ℝ) : Prop where
  pos : 0 < a
  t0 : 0 ≤ t
  /-- the couplings are at most `2J` -/
  t2 : t * a ^ 2 ≤ 2
  C1 : ∀ v, v ≠ 0 → J * isG0 J v ≤ C₁ / (nrm v : ℝ) ^ 2
  C1' : J * isG0 J 0 ≤ C₁
  C2 : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * isG0 J v
  C3 : Mono4 (isG0 J)
  C4 : Slide (isG0 J) c₄
  crit : Crit (isG0 J) J P c₀ c₅ c₆
  /-- (R) -/
  R : ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI (isG J t a) a x ≤ Sig * SP J (isG J 0 1) a * ENNReal.ofReal (Om a x)

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {Sig : ℝ≥0}

lemma flat_fun : flat (isG0 J) = isG J 0 1 := by ext x y; exact flat_is x y

theorem IsingInp.inp (c0 : 0 < c₂) (h : IsingInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig a J t) :
    Inp C₁ c₂ c₄ P c₀ c₅ c₆ Sig a J (isG0 J) (isG J t a) (isU J t a) where
  pos := h.pos
  C1 := h.C1
  C1' := h.C1'
  C2 := h.C2
  C3 := h.C3
  C4 := h.C4
  crit := h.crit
  G0 v := by
    have J0 : (0 : ℝ) ≤ J := J.2
    by_cases z : v = 0
    · subst z; exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.crit.C10) J0
    · have : (0 : ℝ) < nrm v := by exact_mod_cast nrm_pos z
      exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (h.C2 v z)) J0
  approx := bond_approx h.t0 h.t2
  griff := bond_griff h.t0
  mono := bond_mono h.t0
  R := by rw [flat_fun]; exact h.R

/-- **`W/S² → 0` for the Ising bond model on the sphere**, from (R), (C1) to (C6) and the convergence to the flat model. -/
theorem ising_w (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {a t : ℕ → ℝ} {J : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, IsingInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig (a n) (J n) (t n))
    (flt : ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop, ∀ x y, nrm (x - y) ≤ ℓ →
      |(isG (J n) (t n) (a n) x y).toReal / isG0 (J n) (x - y) - 1| ≤ δ) :
    Tendsto (fun n => WP (J n) (isU (J n) (t n) (a n)) (a n) / SP (J n) (isG (J n) (t n) (a n)) (a n) ^ 2) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  rw [← tendsto_add_atTop_iff_nat N]
  have s := tendsto_add_atTop_nat N
  exact w_tendsto (a := fun n => a (n + N)) (J := fun n => J (n + N)) (G₀ := fun n => isG0 (J (n + N))) C0 c0 h4 h6 (ha.comp s)
    (fun n => (hN (n + N) (by omega)).inp c0) fun ℓ δ hδ => s.eventually (flt ℓ δ hδ)

end DSTriviality.Current
