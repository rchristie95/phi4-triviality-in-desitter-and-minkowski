import DSTriviality.PhiMoments

/-!
# Lattice `φ⁴` on the sphere, with an offset in the bonds or in the site term

`phG l mu J t a` is the two-point function in infinite volume for the single-site density `exp(-l φ⁴ - ½ mu φ²)` and the couplings `cp J t a`, and `phU` is `-U₄`.
`phi_approx`: the approximation by blocks of Ising spins.  `bond_griff`, `bond_mono`: `G ≥ G₀` and `lem:mono`.  `phi_w`: `W/S² → 0`, from (R), (C1) to (C6) and the
convergence to the flat model.  The proofs follow `IsingBond.lean`.
-/

open Finset Filter Topology
open scoped ENNReal NNReal

namespace DSTriviality.Phi4

open Current GS
open Spin (Om Om_pos cpl gInf gV g4Inf g4V)

/-- The two-point function in infinite volume. -/
noncomputable def phG (l mu : ℝ) (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ) : Z4 → Z4 → ℝ≥0∞ := gInf (nphi l mu) (cp J t a)

/-- `-U₄` in infinite volume. -/
noncomputable def phU (l mu : ℝ) (J : ℝ≥0) (t : ℝ × ℝ) (a : ℝ) (x y z w : Z4) : ℝ≥0∞ :=
  phG l mu J t a x y * phG l mu J t a z w + phG l mu J t a x z * phG l mu J t a y w + phG l mu J t a x w * phG l mu J t a y z
    - g4Inf (nphi l mu) (cp J t a) x y z w

/-- The two-point function `G₀` of the flat model. -/
noncomputable def phG0 (l mu : ℝ) (J : ℝ≥0) (v : Z4) : ℝ := (phG l mu J 0 1 v 0).toReal

variable {l mu : ℝ} {J : ℝ≥0} {t : ℝ × ℝ} {a : ℝ}

/-- `G` is finite, and bounded on the lattice. -/
lemma phG_le (hl : 0 < l) (ht : 0 ≤ t) (x y : Z4) : phG l mu J t a x y ≤ ENNReal.ofReal (MB l mu J t a) := iSup_le fun V => gV_bound hl ht V x y

lemma phG_top (hl : 0 < l) (ht : 0 ≤ t) (x y : Z4) : phG l mu J t a x y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (phG_le hl ht x y)

lemma ph4_top (hl : 0 < l) (ht : 0 ≤ t) (x y z w : Z4) : g4Inf (nphi l mu) (cp J t a) x y z w ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (iSup_le fun V => g4V_bound (mu := mu) (J := J) (a := a) hl ht V x y z w)

lemma phG_lim (hl : 0 < l) (ht : 0 ≤ t) (x y : Z4) : Tendsto (fun m => ENNReal.ofReal (gV (nphi l mu) (cp J t a) (zb m) x y)) atTop (𝓝 (phG l mu J t a x y)) :=
  lim_boxes fun _ _ h => ENNReal.ofReal_le_ofReal (Spin.gV_mono (nphi_law (mu := mu) hl) (cp_nonneg ht) h x y)

lemma ph4_lim (hl : 0 < l) (ht : 0 ≤ t) (x y z w : Z4) :
    Tendsto (fun m => ENNReal.ofReal (g4V (nphi l mu) (cp J t a) (zb m) x y z w)) atTop (𝓝 (g4Inf (nphi l mu) (cp J t a) x y z w)) :=
  lim_boxes fun _ _ h => ENNReal.ofReal_le_ofReal (Spin.g4V_mono (nphi_law (mu := mu) hl) (cp_nonneg ht) h x y z w)

lemma phU_lim (hl : 0 < l) (ht : 0 ≤ t) (x y z w : Z4) : Tendsto (fun m => UV (nphi l mu) J t a (zb m) x y z w) atTop (𝓝 (phU l mu J t a x y z w)) := by
  have T := fun x y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (phG_le (mu := mu) (J := J) (a := a) hl ht x y)
  have m := fun x y z w => ENNReal.Tendsto.mul (phG_lim (mu := mu) (J := J) (a := a) hl ht x y) (Or.inr (T z w)) (phG_lim hl ht z w) (Or.inr (T x y))
  exact ENNReal.Tendsto.sub (((m x y z w).add (m x z y w)).add (m x w y z)) (ph4_lim hl ht x y z w)
    (Or.inl (by have := T x y; have := T z w; have := T x z; have := T y w; have := T x w; have := T y z; finiteness))

/-- **The approximation.** -/
theorem phi_approx (hl : 0 < l) (ht : 0 ≤ t) (h2 : t.1 * a ^ 2 ≤ 2) : Approx J (phG l mu J t a) (phU l mu J t a) :=
  ⟨zb, fun m x y => ENNReal.ofReal (gV (nphi l mu) (cp J t a) (zb m) x y), fun m => UV (nphi l mu) J t a (zb m),
    fun x => (eventually_ge_atTop (nrm x)).mono fun _ h => mem_zb.2 h, fun m => phi_block hl ht h2 (zb m),
    fun m x y => le_iSup (fun V => ENNReal.ofReal (gV (nphi l mu) (cp J t a) V x y)) (zb m), phG_lim hl ht, phU_lim hl ht⟩

lemma bond_zero (b : ℝ) (x y : Z4) : cp J 0 b x y = cp J 0 1 x y := by simp [cp, cpl]

lemma phG_zero (b : ℝ) : phG l mu J 0 b = phG l mu J 0 1 := by
  unfold phG; congr 1; ext x y; exact bond_zero b x y

/-- The flat model is translation invariant. -/
lemma phG_shift (hl : 0 < l) (x y : Z4) : phG l mu J 0 1 (x - y) 0 = phG l mu J 0 1 x y := by
  have nt : ∀ u v : Z4, Spin.nn (u + -y) (v + -y) ↔ Spin.nn u v := fun u v => by simp [Spin.nn]
  have h := Spin.gInf_equiv (nphi_law (mu := mu) hl) (K := cp J 0 1) (Equiv.addRight (-y)) (fun u v => by
    unfold cp cpl
    by_cases k : Spin.nn u v
    · rw [ite_eq_left k, ite_eq_left (c := Spin.nn (Equiv.addRight (-y) u) (Equiv.addRight (-y) v)) ((nt u v).2 k)]; simp
    · rw [ite_eq_right k, ite_eq_right (c := Spin.nn (Equiv.addRight (-y) u) (Equiv.addRight (-y) v)) (mt (nt u v).1 k)]; simp) x y
  simpa [phG, sub_eq_add_neg] using h

lemma flat_is (hl : 0 < l) (x y : Z4) : flat (phG0 l mu J) x y = phG l mu J 0 1 x y := by
  unfold flat phG0
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (phG_le hl le_rfl _ _)), phG_shift hl]

/-- **Griffiths' inequality** `G ≥ G₀`. -/
theorem bond_griff (hl : 0 < l) (ht : 0 ≤ t) (x y : Z4) : flat (phG0 l mu J) x y ≤ phG l mu J t a x y := by
  rw [flat_is hl, ← phG_zero a]
  refine Spin.gInf_le (nphi_law (mu := mu) hl) (cp_nonneg le_rfl) (fun u v => ?_) x y
  have J0 : (0 : ℝ) ≤ J := J.2
  have := Om_pos a u
  have := Om_pos a v
  unfold cp cpl
  have h1 : 0 ≤ t.1 := ht.1
  have h2 : 0 ≤ t.2 := ht.2
  refine add_le_add ?_ ?_
  · split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ J0
      have : 0 ≤ t.1 * a ^ 2 / 8 * (Om a u * Om a v) := by positivity
      simpa using this
    · exact le_rfl
  · split_ifs
    · have : 0 ≤ t.2 * J * a ^ 2 * (Om a u * Om a u) := by positivity
      simpa using this
    · exact le_rfl

lemma HI_resp (x : Z4) : HI (phG l mu J t a) a x = Spin.resp (nphi l mu) (cp J t a) (fun x => Om a x * (Om a x * Om a x)) x := by
  unfold HI Spin.resp phG
  refine tsum_congr fun y => ?_
  rw [omw_enn, mul_comm]; congr 2; ring

/-- The response is even in each coordinate. -/
lemma HI_flip (hl : 0 < l) (i : Fin 4) (x : Z4) : HI (phG l mu J t a) a (Spin.refl i 0 x) = HI (phG l mu J t a) a x := by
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
  have g : ∀ u v, phG l mu J t a (σ u) (σ v) = phG l mu J t a u v := fun u v => Spin.gInf_equiv (nphi_law (mu := mu) hl) σ (fun u v => by
    unfold cp cpl; simp only [o, σ.injective.eq_iff]
    congr 1
    by_cases k : Spin.nn u v
    · rw [ite_eq_left k, ite_eq_left ((n u v).2 k)]
    · rw [ite_eq_right k, ite_eq_right (mt (n u v).1 k)]) u v
  change HI (phG l mu J t a) a (σ x) = _
  unfold HI
  rw [← Equiv.tsum_eq σ]
  refine tsum_congr fun y => ?_
  rw [g, omw_enn, omw_enn, o]

/-- **The response does not increase if some `|x_i|` increase** (`lem:mono`). -/
theorem bond_mono (hl : 0 < l) (ht : 0 ≤ t) (x y : Z4) (h : ∀ i, |x i| ≤ |y i|) : HI (phG l mu J t a) a y ≤ HI (phG l mu J t a) a x := by
  have J0 : (0 : ℝ) ≤ J := J.2
  -- one coordinate
  have one : ∀ (i : Fin 4) (u v : Z4), |u i| ≤ |v i| → (∀ l, l ≠ i → u l = v l) → HI (phG l mu J t a) a v ≤ HI (phG l mu J t a) a u := fun i u v hi ho => by
    rcases hi.lt_or_eq with k | k
    · rw [HI_resp, HI_resp]
      have := Spin.resp_sphere (nphi_law (mu := mu) hl) (J := (J : ℝ)) (s := t.1 * a ^ 2 / 8) (c := t.2 * J * a ^ 2) (a := a) J0 (by have : 0 ≤ t.1 := ht.1; positivity) (by have : 0 ≤ t.2 := ht.2; positivity) k ho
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
        rw [this, HI_flip hl]
  -- one after the other
  have all : ∀ s : Finset (Fin 4), HI (phG l mu J t a) a (fun l => if l ∈ s then y l else x l) ≤ HI (phG l mu J t a) a x := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      refine (one i (fun l => if l ∈ s then y l else x l) _ ?_ fun l hl => ?_).trans ih
      · simp only [hi, ite_false, mem_insert_self, ite_true]; exact h i
      · simp only [mem_insert, hl, false_or]
  simpa using all univ

/-- What is assumed for the `φ⁴` models at one spacing: (R), the citations (C1) to (C6) for the flat `φ⁴` model with coupling `J`,
and `a > 0`, `t ≥ 0`. -/
structure PhiInp0 (C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ) (Sig : ℝ≥0) (l mu a : ℝ) (J : ℝ≥0) (t : ℝ × ℝ) : Prop where
  lpos : 0 < l
  pos : 0 < a
  t0 : 0 ≤ t
  C1 : ∀ v, v ≠ 0 → J * phG0 l mu J v ≤ C₁ / (nrm v : ℝ) ^ 2
  C1' : J * phG0 l mu J 0 ≤ C₁
  C2 : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * phG0 l mu J v
  C3 : Mono4 (phG0 l mu J)
  C4 : Slide (phG0 l mu J) c₄
  crit : Crit (phG0 l mu J) J P c₀ c₅ c₆
  /-- (R) -/
  R : ∀ x, ENNReal.ofReal (a ^ 2 * J) * HI (phG l mu J t a) a x ≤ Sig * SP J (phG l mu J 0 1) a * ENNReal.ofReal (Om a x)

/-- What is assumed for `W/S² → 0` at one spacing: `PhiInp0`, and that the couplings are at most `2J`. -/
structure PhiInp (C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ) (Sig : ℝ≥0) (l mu a : ℝ) (J : ℝ≥0) (t : ℝ × ℝ) : Prop extends
    PhiInp0 C₁ c₂ c₄ P c₀ c₅ c₆ Sig l mu a J t where
  /-- the couplings are at most `2J` -/
  t2 : t.1 * a ^ 2 ≤ 2

variable {C₁ c₂ c₄ P c₀ c₅ c₆ : ℝ} {Sig : ℝ≥0}

lemma flat_fun (hl : 0 < l) : flat (phG0 l mu J) = phG l mu J 0 1 := by ext x y; exact flat_is hl x y

/-- `G₀ > 0`, from (C1) and (C2). -/
lemma phG0_pos (c0 : 0 < c₂) (C2 : ∀ v, v ≠ 0 → c₂ / (nrm v : ℝ) ^ 3 ≤ J * phG0 l mu J v)
    (crit : Crit (phG0 l mu J) J P c₀ c₅ c₆) (v : Z4) : 0 < phG0 l mu J v := by
  have J0 : (0 : ℝ) ≤ J := J.2
  refine pos_of_mul_pos_right (a := (J : ℝ)) ?_ J0
  by_cases h : v = 0
  · rw [h]; linarith [crit.C10]
  · have : (0 : ℝ) < nrm v := by exact_mod_cast nrm_pos h
    exact lt_of_lt_of_le (by positivity) (C2 v h)

theorem PhiInp.inp (c0 : 0 < c₂) (h : PhiInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig l mu a J t) :
    Inp C₁ c₂ c₄ P c₀ c₅ c₆ Sig a J (phG0 l mu J) (phG l mu J t a) (phU l mu J t a) where
  pos := h.pos
  C1 := h.C1
  C1' := h.C1'
  C2 := h.C2
  C3 := h.C3
  C4 := h.C4
  crit := h.crit
  G0 := phG0_pos c0 h.C2 h.crit
  approx := phi_approx h.lpos h.t0 h.t2
  griff := bond_griff h.lpos h.t0
  mono := bond_mono h.lpos h.t0
  R := by rw [flat_fun h.lpos]; exact h.R

/-- **`W/S² → 0` for the `φ⁴` models on the sphere**, from (R), (C1) to (C6) and the convergence to the flat model. -/
theorem phi_w (C0 : 0 < C₁) (c0 : 0 < c₂) (h4 : 0 < c₄) (h6 : 0 ≤ c₆) {l mu a : ℕ → ℝ} {t : ℕ → ℝ × ℝ} {J : ℕ → ℝ≥0} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, PhiInp C₁ c₂ c₄ P c₀ c₅ c₆ Sig (l n) (mu n) (a n) (J n) (t n))
    (flt : ∀ (ℓ : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop, ∀ x y, nrm (x - y) ≤ ℓ →
      |(phG (l n) (mu n) (J n) (t n) (a n) x y).toReal / phG0 (l n) (mu n) (J n) (x - y) - 1| ≤ δ) :
    Tendsto (fun n => WP (J n) (phU (l n) (mu n) (J n) (t n) (a n)) (a n) / SP (J n) (phG (l n) (mu n) (J n) (t n) (a n)) (a n) ^ 2) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  rw [← tendsto_add_atTop_iff_nat N]
  have s := tendsto_add_atTop_nat N
  exact w_tendsto (a := fun n => a (n + N)) (J := fun n => J (n + N)) (G₀ := fun n => phG0 (l (n + N)) (mu (n + N)) (J (n + N))) C0 c0 h4 h6 (ha.comp s)
    (fun n => (hN (n + N) (by omega)).inp c0) fun ℓ δ hδ => s.eventually (flt ℓ δ hδ)

end DSTriviality.Phi4
