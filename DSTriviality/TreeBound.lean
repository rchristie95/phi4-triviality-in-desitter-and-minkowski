import DSTriviality.TreePoint

/-!
# The improved tree bound (`thm:tree`), conditionally

`tree_bound` bounds `W = ∑ w(x) w(y) w(z) w(t) |U₄(x, y, z, t)|` for block spins with any `b`, in lattice units.  The hypotheses are
collected in `Crit` (properties of the free propagator) and, for every good origin `u ∈ U`, in `GoodAt`.
-/

open Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.Current

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ}

/-! ## The four-point function -/

/-- `-U₄` of four spins: `⟨XY⟩⟨ZT⟩ + ⟨XZ⟩⟨YT⟩ + ⟨XT⟩⟨YZ⟩ - ⟨XYZT⟩`.  By `u4_add` the subtraction is not truncated. -/
noncomputable def u4 {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0) (X Y Z' T : S) : ℝ≥0∞ :=
  cr K (dl X + dl Y) * cr K (dl Z' + dl T) + cr K (dl X + dl Z') * cr K (dl Y + dl T) + cr K (dl X + dl T) * cr K (dl Y + dl Z')
    - cr K (dl X + dl Y + (dl Z' + dl T))

/-- `-U₄(x, y, z, t)` of the field `χ_x = Q ∑_i σ_{x,i}`. -/
noncomputable def U4B (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (x y z t : V) : ℝ≥0∞ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * u4 K (x, i) (y, j) (z, k) (t, l)

/-- `W = ∑ w(x) w(y) w(z) w(t) |U₄(x, y, z, t)|`. -/
noncomputable def W4 (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (w : V → ℝ≥0) : ℝ≥0∞ :=
  ∑ x, ∑ y, ∑ z, ∑ t, (w x : ℝ≥0∞) * w y * w z * w t * U4B K Q x y z t

section
variable {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0)

open Classical in
lemma u4_two (X Y Z' T : S) :
    u4 K X Y Z' T = 2 * ep K (dl X + dl Y) (dl Z' + dl T) (fun n n' => if con (pos univ (n + n')) X Z' then 1 else 0) := by
  unfold u4
  rw [u4_eq]
  exact ENNReal.add_sub_cancel_left (cr_top K _)

lemma u4_add (X Y Z' T : S) : cr K (dl X + dl Y + (dl Z' + dl T)) + u4 K X Y Z' T
    = cr K (dl X + dl Y) * cr K (dl Z' + dl T) + cr K (dl X + dl Z') * cr K (dl Y + dl T) + cr K (dl X + dl T) * cr K (dl Y + dl Z') := by
  classical
  rw [u4_two, u4_eq]

lemma u4_le (X Y Z' T : S) : u4 K X Y Z' T ≤ 2 * (cr K (dl X + dl Y) * cr K (dl Z' + dl T)) := by
  classical
  rw [u4_two, ← ep_one]
  exact mul_le_mul_right (ep_mono' K fun _ _ => ite_one_le _) _

lemma u4_le' (X Y Z' T : S) : u4 K X Y Z' T ≤ 2 * (cr K (dl X + dl Z') * cr K (dl Y + dl T)) := by
  refine le_trans (le_of_eq ?_) (u4_le K X Z' Y T)
  unfold u4
  have e : (dl X + dl Y + (dl Z' + dl T) : S → ZMod 2) = dl X + dl Z' + (dl Y + dl T) := by abel
  rw [e, add_comm (dl Y) (dl Z'), add_comm (cr K (dl X + dl Y) * _)]

end

lemma W4_eq (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (w : V → ℝ≥0) :
    W4 K Q w = ∑ X : V × Fin b, ∑ Z' : V × Fin b, ∑ Y : V × Fin b, ∑ T : V × Fin b, wq Q w X Z' Y T * u4 K X Y Z' T := by
  rw [s23]
  simp only [Fintype.sum_prod_type]
  unfold W4 U4B
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have a1 : ∀ F : V → V → V → Fin b → ℝ≥0∞, ∑ y, ∑ z, ∑ t, ∑ i, F y z t i = ∑ i, ∑ y, ∑ z, ∑ t, F y z t i := fun F => by
    rw [sum_comm (s := (univ : Finset (Fin b)))]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin b)))]
    exact sum_congr rfl fun z _ => sum_comm
  have a2 : ∀ F : V → V → Fin b → ℝ≥0∞, ∑ z, ∑ t, ∑ i, F z t i = ∑ i, ∑ z, ∑ t, F z t i := fun F => by
    rw [sum_comm (s := (univ : Finset (Fin b)))]
    exact sum_congr rfl fun z _ => sum_comm
  rw [a1]
  refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
  rw [a2]
  refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun t _ => sum_congr rfl fun l _ => ?_
  unfold wq; ring

/-! ## The bound with the scales -/

/-- The weight near `u`. -/
def wN (p : V → Z4) (L : ℕ) (w : V → ℝ≥0) (u : V) : V → ℝ≥0 := fun y => if nrm (p y - p u) ≤ L then w y else 0
/-- The weight far from `u`. -/
def wF (p : V → Z4) (L : ℕ) (w : V → ℝ≥0) (u : V) : V → ℝ≥0 := fun y => if nrm (p y - p u) ≤ L then 0 else w y

lemma wNF (p : V → Z4) (L : ℕ) (w : V → ℝ≥0) (u : V) : (fun y => wN p L w u y + wF p L w u y) = w := by
  funext y; unfold wN wF; split_ifs <;> simp

/-- **A good origin `u`.**  With `u` as origin: `V` contains the box `Λ_{L/2}`; (H1), (C1), (C2) hold (`Prop4`); (H2) holds for the sources
farther than `L` from `u`; the sources within `L` of `u` contribute at most `η S(u)` to `S(u) = ∑_y G(u, y) w(y)`. -/
structure GoodAt (K : Sym2 (V × Fin b) → ℝ≥0) (Q J : ℝ≥0) (p : V → Z4) (G₀ : Z4 → ℝ) (L : ℕ) (η C₁ c₂ : ℝ) (w : V → ℝ≥0) (u : V) : Prop where
  box : ∀ z : Z4, 2 * nrm z ≤ L → ∃ v, p v - p u = z
  prop4 : Prop4 (fun v => p v - p u) K Q J G₀ L η C₁ c₂
  H2 : ∀ x v, 2 * nrm (p x - p u) ≤ L → 2 * nrm (p v - p u) ≤ L →
    |(hh K Q univ (wF p L w u) x).toReal / (hh K Q univ (wF p L w u) v).toReal - 1| ≤ η
  near : hh K Q univ (wN p L w u) u ≤ ENNReal.ofReal η * hh K Q univ w u

variable {K : Sym2 (V × Fin b) → ℝ≥0} {Q : ℝ≥0} {J : ℝ≥0} {p : V → Z4} {G₀ : Z4 → ℝ} {L : ℕ} {η C₁ c₂ P c₀ c₅ c₆ : ℝ}

lemma hh_mono {w w' : V → ℝ≥0} (h : ∀ y, w y ≤ w' y) (u : V) : hh K Q univ w u ≤ hh K Q univ w' u :=
  sum_le_sum fun y _ => mul_le_mul_right (by exact_mod_cast h y) _

/-- Few annuli around `u`: near and far sources. -/
theorem few_all [DecidableRel fun v w : V => nn (p v) (p w)] (hN : Near K Q (fun v w => nn (p v) (p w)) J) {u : V} {w : V → ℝ≥0}
    (near : hh K Q univ (wN p L w u) u ≤ ENNReal.ofReal η * hh K Q univ w u) {ℓ : ℕ → ℕ} {T : ℕ} {δ : ℝ} {ε : ℝ≥0∞}
    (far : SS K Q (wF p L w u) (wF p L w u) w (fun X Z' Y T' m m' => Meet u X Z' Y T' m m' * Few p ℓ T δ u X Z' m m')
      ≤ 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * hh K Q univ (wF p L w u) u ^ 2 * ε) :
    SS K Q w w w (fun X Z' Y T' m m' => Meet u X Z' Y T' m m' * Few p ℓ T δ u X Z' m m')
      ≤ 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * hh K Q univ w u ^ 2 * (2 * ENNReal.ofReal η + ε) := by
  set Φ : V × Fin b → V × Fin b → V × Fin b → V × Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞ :=
    fun X Z' Y T' m m' => Meet u X Z' Y T' m m' * Few p ℓ T δ u X Z' m m' with hΦ
  have le : ∀ w₁ w₂, SS K Q w₁ w₂ w Φ ≤ SS K Q w₁ w₂ w (Meet u) := fun w₁ w₂ => SS_mono K Q fun X Z' Y T' m m' _ _ => by
    refine (mul_le_mul_right ?_ _).trans_eq (mul_one _)
    unfold Few; split_ifs <;> simp
  have e : SS K Q w w w Φ = SS K Q (wN p L w u) w w Φ + (SS K Q (wF p L w u) (wN p L w u) w Φ + SS K Q (wF p L w u) (wF p L w u) w Φ) := by
    rw [← SS_snd, wNF, ← SS_fst, wNF]
  have fw : hh K Q univ (wF p L w u) u ≤ hh K Q univ w u := hh_mono (fun y => by unfold wF; split_ifs <;> simp) u
  rw [e]
  set H := hh K Q univ w u
  set M := 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2
  have b1 : SS K Q (wN p L w u) w w Φ ≤ M * (ENNReal.ofReal η * H * H) :=
    ((le _ _).trans (plain hN _ _ _ u)).trans (mul_le_mul_right (mul_le_mul_left near _) _)
  have b2 : SS K Q (wF p L w u) (wN p L w u) w Φ ≤ M * (H * (ENNReal.ofReal η * H)) :=
    ((le _ _).trans (plain hN _ _ _ u)).trans (mul_le_mul_right (mul_le_mul' fw near) _)
  have b3 : SS K Q (wF p L w u) (wF p L w u) w Φ ≤ M * H ^ 2 * ε :=
    far.trans (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left fw 2) _) _)
  exact (add_le_add b1 (add_le_add b2 b3)).trans_eq (by ring)

open Classical in
/-- The bound in terms of the number `T` of scales. -/
theorem tree_scales (hN : Near K Q (fun v w => nn (p v) (p w)) J) (w : V → ℝ≥0) (U : Finset V) {ℓ : ℕ → ℕ} {T : ℕ} {δ : ℝ} {ε : ℝ≥0∞}
    (g : U.Nonempty → (2 ≤ T → 0 < ℓ 1) ∧ (∀ j k, j ≤ k → k ≤ T → ℓ j ≤ ℓ k) ∧ ∀ k, 2 ≤ k → k < T → 2 ^ k * ℓ (k - 1) ≤ ℓ k)
    (few : ∀ u ∈ U, SS K Q w w w (fun X Z' Y T' m m' => Meet u X Z' Y T' m m' * Few p ℓ T δ u X Z' m m')
      ≤ 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * hh K Q univ w u ^ 2 * ε) :
    W4 K Q w ≤ 12 * ∑ x, (w x : ℝ≥0∞) ^ 2 * hh K Q univ w x ^ 2
      + 2 * (16 * J * ∑ x, w x * hh K Q univ w x ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w x
        + ∑ u ∈ Uᶜ, 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * hh K Q univ w u ^ 2
        + (ENNReal.ofReal (2 ^ (-(δ * T))) + ε) * ∑ u ∈ U, 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * hh K Q univ w u ^ 2) := by
  set B : V → ℝ≥0∞ := fun u => 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * hh K Q univ w u ^ 2 with hB
  set D : V × Fin b → V × Fin b → V × Fin b → V × Fin b → Prop := fun X Z' Y T' => X.1 ≠ T'.1 ∧ Y.1 ≠ T'.1 ∧ Y.1 ≠ Z'.1 with hD
  set Φ : V × Fin b → V × Fin b → V × Fin b → V × Fin b → (Sym2 (V × Fin b) → ℕ) → (Sym2 (V × Fin b) → ℕ) → ℝ≥0∞ :=
    fun X Z' Y T' m m' => if D X Z' Y T' then (if Disjoint (cl X m) (cl Z' m') then 0 else 1) else 0 with hΦ
  have pl : ∀ u, SS K Q w w w (Meet u) ≤ B u := fun u => (plain hN w w w u).trans_eq (by simp only [hB]; ring)
  have s1 : W4 K Q w ≤ 2 * (6 * ∑ x, (w x : ℝ≥0∞) ^ 2 * hh K Q univ w x ^ 2) + 2 * SS K Q w w w Φ := by
    rw [W4_eq, ← coin_all (K := K)]
    unfold SS
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun X _ => sum_le_sum fun Z' _ => sum_le_sum fun Y _ => sum_le_sum fun T' _ => ?_
    have h : u4 K X Y Z' T' ≤ 2 * cq K X Z' Y T' + 2 * ep K (dl X + dl Y) 0 fun n n₃ => ep K (dl Z' + dl T') 0 fun n₂ n₄ => Φ X Z' Y T' (n + n₃) (n₂ + n₄) := by
      by_cases k : D X Z' Y T'
      · refine le_trans ?_ le_add_self
        rw [u4_two]
        refine mul_le_mul_right ((four_le K X Y Z' T').trans_eq ?_) _
        simp only [hΦ, ite_eq_left k]
      · refine le_trans ((u4_le K X Y Z' T').trans (mul_le_mul_right ?_ _)) le_self_add
        have : 1 ≤ eqv X Z' + eqv X T' + eqv Y Z' + eqv Y T' := by
          by_cases a1 : X.1 = T'.1
          · have : eqv X T' = 1 := ite_eq_left a1
            rw [this, add_assoc, add_right_comm]; exact le_add_self
          by_cases a2 : Y.1 = T'.1
          · have : eqv Y T' = 1 := ite_eq_left a2
            rw [this]; exact le_add_self
          by_cases a3 : Y.1 = Z'.1
          · have : eqv Y Z' = 1 := ite_eq_left a3
            rw [this, add_right_comm]; exact le_add_self
          exact absurd ⟨a1, a2, a3⟩ k
        unfold cq
        refine le_trans ?_ le_self_add
        exact (one_mul _).symm.trans_le (mul_le_mul_left this _)
    refine (mul_le_mul_right h _).trans_eq ?_
    unfold wq; ring
  have s2 : SS K Q w w w Φ ≤ 16 * J * ∑ x, w x * hh K Q univ w x ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w x
      + ∑ u ∈ Uᶜ, B u + ENNReal.ofReal (2 ^ (-(δ * T))) * ∑ u ∈ U, B u + ∑ u ∈ U, B u * ε := by
    refine (SS_mono K Q fun X Z' Y T' m m' _ _ => ?_).trans ((SS_add K Q).le.trans (add_le_add ((SS_add K Q).le.trans (add_le_add ((SS_add K Q).le.trans
      (add_le_add (ends w hN) ((SS_sum K Q Uᶜ fun u => Meet u).le.trans (sum_le_sum fun u _ => pl u))))
      ((SS_mulc K Q _).le.trans (mul_le_mul_right ((SS_sum K Q U fun u => Meet u).le.trans (sum_le_sum fun u _ => pl u)) _))))
      ((SS_sum K Q U fun u X Z' Y T' m m' => Meet u X Z' Y T' m m' * Few p ℓ T δ u X Z' m m').le.trans (sum_le_sum few))))
    simp only [hΦ]
    by_cases k : D X Z' Y T'
    · rw [ite_eq_left k]; exact cases_le U g k m m'
    · rw [ite_eq_right k]; exact zero_le
  refine (s1.trans (add_le_add le_rfl (mul_le_mul_right s2 _))).trans_eq ?_
  rw [← sum_mul]; ring

/-! ## The maximum over neighbours -/

open Classical in
/-- `max S(u')` over `u' = u` and the neighbours `u'` of `u`. -/
noncomputable def Rb (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0) (p : V → Z4) (w : V → ℝ≥0) (u : V) : ℝ≥0∞ :=
  univ.sup fun v => if v = u ∨ nn (p u) (p v) then hh K Q univ w v else 0

lemma le_Rb {w : V → ℝ≥0} {u v : V} (h : v = u ∨ nn (p u) (p v)) : hh K Q univ w v ≤ Rb K Q p w u := by
  classical
  have := le_sup (f := fun v => if v = u ∨ nn (p u) (p v) then hh K Q univ w v else 0) (mem_univ v)
  rwa [ite_eq_left h] at this

open Classical in
lemma RN_le (hp : Function.Injective p) (w : V → ℝ≥0) (u : V) : RN K Q (fun v w => nn (p v) (p w)) w u ≤ 8 * Rb K Q p w u := by
  unfold RN
  rw [← sum_filter]
  have c : (univ.filter fun v => nn (p u) (p v)).card ≤ 8 := by
    have h : (univ.filter fun v => nn (p u) (p v)).image p
        ⊆ (univ : Finset (Fin 4 × Bool)).image fun q => Function.update (p u) q.1 (p u q.1 + if q.2 then 1 else -1) := fun z hz => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
      obtain ⟨i, e, he⟩ := (mem_filter.1 hv).2
      exact mem_image.2 ⟨(i, e), mem_univ _, he.symm⟩
    have := (card_le_card h).trans card_image_le
    rw [card_image_of_injective _ hp] at this
    simpa using this
  refine (sum_le_card_nsmul _ _ (Rb K Q p w u) fun v hv => le_Rb (Or.inr (mem_filter.1 hv).2)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast c) _

/-! ## The theorem -/

/-- Growth of the scales, in the form needed for the covering lemma. -/
lemma grow_cover {ℓ : ℕ → ℕ} {T : ℕ} (h1 : 1 ≤ T → 3 ≤ ℓ 1) (gr : ∀ k, 1 ≤ k → k < T → ℓ k ^ (768 * 128 + 1) ≤ ℓ (k + 1)) :
    ∀ k, 2 ≤ k → k < T → 2 ^ k * ℓ (k - 1) ≤ ℓ k := by
  have gr' : ∀ k, 1 ≤ k → k < T → 1 ≤ ℓ k → ℓ k ^ 3 ≤ ℓ (k + 1) := fun k a b c => (Nat.pow_le_pow_right c (by norm_num)).trans (gr k a b)
  have low : ∀ k, 1 ≤ k → k ≤ T → 2 ^ k ≤ ℓ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro h; have := h1 h; omega
    | succ k hk ih =>
      intro h
      have i := ih (by omega)
      have p1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have p2 : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      have := gr' k hk (by omega) (p1.trans i)
      calc 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
        _ ≤ ℓ k * (ℓ k * ℓ k) := Nat.mul_le_mul i (by nlinarith)
        _ = ℓ k ^ 3 := by ring
        _ ≤ _ := this
  intro k h2 hT
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have i := low j (by omega) (by omega)
  have p2 : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  calc 2 ^ (j + 1) * ℓ j = 2 ^ j * 2 * ℓ j := by rw [pow_succ]
    _ ≤ ℓ j * ℓ j * ℓ j := Nat.mul_le_mul_right _ (Nat.mul_le_mul i (p2.trans i))
    _ = ℓ j ^ 3 := by ring
    _ ≤ _ := gr' j (by omega) (by omega) (by omega)

/-- **The improved tree bound (`thm:tree`), conditionally**, in lattice units and for block spins with any number `b` of Ising spins.
The constants depend only on those in (C1), (C2), (C5), (C6).

Hypotheses: exchangeable blocks (`Exch`); couplings at most `2JQ²` between neighbours and zero otherwise (`Near`); `V` is a finite subset of
`ℤ⁴`; the free propagator `G₀` satisfies (C5), (C6) and `J G₀(0) ≥ 1/8` (`Crit`); every `u ∈ U` is a good origin (`GoodAt`), with
`η ≤ 1 / log L`; `L ≥ 32`. -/
theorem tree_bound {C₁ c₂ P c₀ c₅ c₆ : ℝ} (h6 : 0 ≤ c₆) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} {K : Sym2 (V × Fin b) → ℝ≥0} {Q J : ℝ≥0} {p : V → Z4} {G₀ : Z4 → ℝ} {L : ℕ}
      {η : ℝ} (_ : Exch K) (_ : Near K Q (fun v w => nn (p v) (p w)) J) (_ : Function.Injective p) (_ : Crit G₀ J P c₀ c₅ c₆)
      (_ : 32 ≤ L) (_ : η ≤ 1 / Real.log L) (w : V → ℝ≥0) (U : Finset V) (_ : ∀ u ∈ U, GoodAt K Q J p G₀ L η C₁ c₂ w u),
      W4 K Q w ≤ ENNReal.ofReal C * ((J : ℝ≥0∞) ^ 2 * ∑ u ∈ Uᶜ, Rb K Q p w u ^ 4
        + ENNReal.ofReal ((bub G₀ 0 / bub G₀ L) ^ c + η) * ((J : ℝ≥0∞) ^ 2 * ∑ u ∈ U, Rb K Q p w u ^ 4)
        + J * ∑ x, w x * Rb K Q p w x ^ 3 + ∑ x, (w x : ℝ≥0∞) ^ 2 * hh K Q univ w x ^ 2) := by
  classical
  obtain ⟨Δ, d1, d2, d3⟩ := delta_ex (C₁ := C₁) (c₂ := c₂) (P := P) (c₀ := c₀) (c₅ := c₅) h6
  set δ := dCl (cInt c₆) with hδ
  have δ0 : 0 < δ := dCl_pos (cInt_pos h6) (cInt_le h6)
  set D := (1 + 8 * c₆) * Δ with hD
  have D1 : 1 < D := by nlinarith
  have lD : 0 < Real.log D := Real.log_pos D1
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := δ * Real.log 2 / Real.log D with hc
  have c0 : 0 < c := by positivity
  refine ⟨2048 * (3 * 2 ^ δ + 2), c, by positivity, c0, ?_⟩
  intro V _ _ b K Q J p G₀ L η hK hN hp R hL hη w U hU
  have J0 : (0 : ℝ) < J := lt_of_le_of_ne J.2 fun h => by have := R.C10; rw [← h] at this; norm_num at this
  have g0 : G₀ 0 ≠ 0 := fun h => by have := R.C10; rw [h] at this; norm_num at this
  obtain ⟨ℓ, T, S⟩ := scales_ex g0 d1 L
  set RR : V → ℝ≥0∞ := Rb K Q p w with hRR
  set H : V → ℝ≥0∞ := hh K Q univ w with hH
  have HR : ∀ u, H u ≤ RR u := fun u => le_Rb (Or.inl rfl)
  have NR : ∀ u, RN K Q (fun v w => nn (p v) (p w)) w u ≤ 8 * RR u := fun u => by
    refine le_trans (le_of_eq ?_) (RN_le hp w u)
    unfold RN
    exact sum_congr rfl fun v _ => by congr
  -- the scales, if there is a good origin
  have sc : ∀ u ∈ U, (1 ≤ T → 3 ≤ ℓ 1) ∧ (∀ k, 1 ≤ k → k < T → ℓ k ^ (768 * 128 + 1) ≤ ℓ (k + 1)) ∧
        (∀ k, 2 ≤ k → k < T → 47775744 * 66 * C₁ ^ 2 ≤ cInt c₆ * 2 * ℓ k) ∧
        ∀ k, 2 ≤ k → k < T → cThm C₁ c₂ P c₀ c₅ 2 4 * (1 / √(Real.log (ℓ k - 1 : ℕ)) + √η) ≤ cInt c₆ * (1 - cInt c₆) ^ k := fun u hu => by
    have A := (hU u hu).prop4
    exact d3 J0 R (fun v hv => by
      have n1 : (1 : ℝ) ≤ nrm v := by exact_mod_cast nrm_pos hv
      refine ⟨(div_nonneg A.c0.le (by positivity)).trans (A.C2 v hv), (A.C1 v hv).trans (div_le_self A.C0 (one_le_pow₀ n1))⟩) hη S
  set x : ℝ := 2 ^ (-(δ * T)) with hx
  have x0 : 0 ≤ x := by positivity
  have main := tree_scales hN w U (ℓ := ℓ) (T := T) (δ := δ) (ε := 2 * ENNReal.ofReal η + ENNReal.ofReal (2 * x))
    (fun ⟨u, hu⟩ => by
      obtain ⟨e1, e2, _, _⟩ := sc u hu
      exact ⟨fun h => by have := e1 (by omega); omega, fun j k a b => S.mono g0 d1 a b, grow_cover e1 e2⟩)
    fun u hu => by
      obtain ⟨e1, e2, e3, e4⟩ := sc u hu
      have A := hU u hu
      refine few_all hN A.near (few_far hN h6 fun s hs => ?_)
      exact AA_far hK hN hp R A.box A.prop4 d2 S d1 (fun h => by have := e1 h; omega) e2 e3 e4
        (fun y hy => by
          by_contra k
          exact hy (ite_eq_left (not_lt.1 k))) A.H2 hs
  -- the number of scales
  have small : ∀ u ∈ U, x + (2 * η + 2 * x) ≤ (3 * 2 ^ δ + 2) * ((bub G₀ 0 / bub G₀ L) ^ c + η) := fun u hu => by
    have η0 := (hU u hu).prop4.η0
    have cnt := S.count g0 h6 R.C6 d1 (sc u hu).1 hL
    rw [← hD] at cnt
    have b0 := bub_pos g0 0
    have bL := bub_pos g0 L
    have q : D ^ (-((T : ℝ) + 1)) ≤ bub G₀ 0 / bub G₀ L := by
      rw [Real.rpow_neg (by linarith), inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ b0]
      have : D ^ ((T : ℝ) + 1) = D ^ (T + 1) := by rw [← Real.rpow_natCast]; push_cast; rfl
      rw [this]; exact cnt
    have q2 := Real.rpow_le_rpow (by positivity) q c0.le
    have q3 : (D ^ (-((T : ℝ) + 1))) ^ c = 2 ^ (-(δ * T)) * 2 ^ (-δ) := by
      rw [← Real.rpow_mul (by linarith), ← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by norm_num)]
      congr 1
      rw [hc]; field_simp; ring
    rw [q3] at q2
    have q4 : x ≤ 2 ^ δ * (bub G₀ 0 / bub G₀ L) ^ c := by
      calc x = 2 ^ δ * (x * 2 ^ (-δ)) := by
            rw [mul_left_comm, ← Real.rpow_add (by norm_num)]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left q2 (by positivity)
    have q5 : 0 ≤ (bub G₀ 0 / bub G₀ L) ^ c := by positivity
    have q6 : (0 : ℝ) < 2 ^ δ := by positivity
    nlinarith [mul_nonneg q6.le η0]
  have t0 : (1 : ℝ) ≤ 3 * 2 ^ δ + 2 := by have : (0 : ℝ) < 2 ^ δ := by positivity
                                          linarith
  set C : ℝ := 2048 * (3 * 2 ^ δ + 2) with hC
  have C1 : (2048 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    rw [show (2048 : ℝ≥0∞) = ENNReal.ofReal 2048 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by rw [hC]; linarith)
  have B4 : ∀ u, 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * H u ^ 2 ≤ 1024 * (J ^ 2 * RR u ^ 4) := fun u =>
    (mul_le_mul' (mul_le_mul_right (pow_le_pow_left (NR u) 2) _) (pow_le_pow_left (HR u) 2)).trans_eq (by ring)
  have B3 : ∀ u, (w u : ℝ≥0∞) * H u ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ≤ 8 * (w u * RR u ^ 3) := fun u =>
    (mul_le_mul' (mul_le_mul_right (pow_le_pow_left (HR u) 2) _) (NR u)).trans_eq (by ring)
  have t1 : 12 * ∑ x, (w x : ℝ≥0∞) ^ 2 * H x ^ 2 ≤ ENNReal.ofReal C * ∑ x, (w x : ℝ≥0∞) ^ 2 * H x ^ 2 :=
    mul_le_mul_left ((by norm_num : (12 : ℝ≥0∞) ≤ 2048).trans C1) _
  have t2 : 2 * (16 * (J : ℝ≥0∞) * ∑ x, w x * H x ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w x) ≤ ENNReal.ofReal C * (J * ∑ x, w x * RR x ^ 3) := by
    calc _ ≤ 2 * (16 * (J : ℝ≥0∞) * ∑ x, 8 * (w x * RR x ^ 3)) := mul_le_mul_right (mul_le_mul_right (sum_le_sum fun u _ => B3 u) _) _
      _ = 256 * (J * ∑ x, w x * RR x ^ 3) := by rw [← mul_sum]; ring
      _ ≤ _ := mul_le_mul_left ((by norm_num : (256 : ℝ≥0∞) ≤ 2048).trans C1) _
  have t3 : 2 * ∑ u ∈ Uᶜ, 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * H u ^ 2 ≤ ENNReal.ofReal C * (J ^ 2 * ∑ u ∈ Uᶜ, RR u ^ 4) := by
    calc _ ≤ 2 * ∑ u ∈ Uᶜ, 1024 * ((J : ℝ≥0∞) ^ 2 * RR u ^ 4) := mul_le_mul_right (sum_le_sum fun u _ => B4 u) _
      _ = 2048 * (J ^ 2 * ∑ u ∈ Uᶜ, RR u ^ 4) := by rw [← mul_sum, ← mul_sum]; ring
      _ ≤ _ := mul_le_mul_left C1 _
  have t4 : 2 * ((ENNReal.ofReal x + (2 * ENNReal.ofReal η + ENNReal.ofReal (2 * x))) * ∑ u ∈ U, 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * H u ^ 2)
      ≤ ENNReal.ofReal C * (ENNReal.ofReal ((bub G₀ 0 / bub G₀ L) ^ c + η) * (J ^ 2 * ∑ u ∈ U, RR u ^ 4)) := by
    rcases U.eq_empty_or_nonempty with e | ⟨u, hu⟩
    · rw [e]; simp
    have η0 := (hU u hu).prop4.η0
    have e1 : ENNReal.ofReal x + (2 * ENNReal.ofReal η + ENNReal.ofReal (2 * x)) = ENNReal.ofReal (x + (2 * η + 2 * x)) := by
      rw [ENNReal.ofReal_add x0 (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 2) (q := η) (by norm_num)]
      norm_num
    have e2 : 2048 * ENNReal.ofReal (x + (2 * η + 2 * x)) ≤ ENNReal.ofReal C * ENNReal.ofReal ((bub G₀ 0 / bub G₀ L) ^ c + η) := by
      rw [show (2048 : ℝ≥0∞) = ENNReal.ofReal 2048 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hC, mul_assoc]
      exact mul_le_mul_of_nonneg_left (small u hu) (by norm_num)
    rw [e1]
    calc _ ≤ 2 * (ENNReal.ofReal (x + (2 * η + 2 * x)) * ∑ u ∈ U, 1024 * ((J : ℝ≥0∞) ^ 2 * RR u ^ 4)) :=
          mul_le_mul_right (mul_le_mul_right (sum_le_sum fun u _ => B4 u) _) _
      _ = 2048 * ENNReal.ofReal (x + (2 * η + 2 * x)) * (J ^ 2 * ∑ u ∈ U, RR u ^ 4) := by rw [← mul_sum, ← mul_sum]; ring
      _ ≤ _ := (mul_le_mul_left e2 _).trans_eq (mul_assoc _ _ _)
  calc W4 K Q w ≤ _ := main
    _ = 12 * ∑ x, (w x : ℝ≥0∞) ^ 2 * H x ^ 2
      + (2 * (16 * (J : ℝ≥0∞) * ∑ x, w x * H x ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w x)
      + 2 * ∑ u ∈ Uᶜ, 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * H u ^ 2
      + 2 * ((ENNReal.ofReal x + (2 * ENNReal.ofReal η + ENNReal.ofReal (2 * x))) * ∑ u ∈ U, 16 * (J : ℝ≥0∞) ^ 2 * RN K Q (fun v w => nn (p v) (p w)) w u ^ 2 * H u ^ 2)) := by ring
    _ ≤ _ := add_le_add t1 (add_le_add (add_le_add t2 t3) t4)
    _ = _ := by ring

end DSTriviality.Current
