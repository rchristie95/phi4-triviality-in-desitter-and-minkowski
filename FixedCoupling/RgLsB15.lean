import FixedCoupling.RgLsB11
import FixedCoupling.RgLsB12
import FixedCoupling.RgMom4
/-!
Package S4b (second half), part 15: rules for finite sums of `lsB_Rp`, and `lsB_Rp` for a term of the second cumulant: a coefficient, a product of
contractions `D D' Γ(a,b)`, and `2`, `4` or `6` fields at `a`, `b`.
-/
open Finset MeasureTheory
open scoped NNReal
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace Rg
section rules
variable {P : ℕ} {S : ℝ} {M : ℕ} [NeZero M] {ω0 : norm_Site 4 M → ℝ} {A A' : ℝ} {U : Set (norm_Site 4 M → ℝ)} {Q Q' : (norm_Site 4 M → ℝ) → ℝ}
  {k k' : ∀ i : Fin 33, norm_Site 4 M → (Fin (2 * i + 1) → norm_Site 4 M) → ℝ}

theorem lsB_Rp.mono (h : lsB_Rp P S ω0 A U Q k) (hA : A ≤ A') (ω00 : ∀ x, 0 ≤ ω0 x) : lsB_Rp P S ω0 A' U Q k :=
  ⟨h.sm, h.ev, h.k0, fun i x j => (h.k3 i x j).trans hA, fun i j z => (h.k4 i j z).trans hA, h.rep, fun χ hχ f H f' H' hf hf' =>
    (h.J2 χ hχ f H f' H' hf hf').trans (mul_le_mul_of_nonneg_right hA (sum_nonneg fun x _ => mul_nonneg (mul_nonneg (ω00 x) (hf.nonneg x)) (hf'.nonneg x)))⟩

theorem lsB_Rp.const (A0 : 0 ≤ A) (ω00 : ∀ x, 0 ≤ ω0 x) (c : ℝ) : lsB_Rp P S ω0 A U (fun _ => c) (fun _ _ _ => 0) where
  sm := contDiff_const
  ev _ := rfl
  k0 _ _ _ := le_rfl
  k3 _ _ _ := by simpa using A0
  k4 _ _ _ := by simpa using A0
  rep f H _ := ⟨fun _ _ _ => 0, fun χ => by simp, fun i β y => by simp⟩
  J2 χ _ f H f' H' hf hf' := by
    have : iteratedFDeriv ℝ 2 (fun _ : norm_Site 4 M → ℝ => c) χ = 0 := by rw [iteratedFDeriv_const_of_ne (by norm_num)]; rfl
    rw [this]; simp
    exact mul_nonneg A0 (sum_nonneg fun x _ => mul_nonneg (mul_nonneg (ω00 x) (hf.nonneg x)) (hf'.nonneg x))

theorem lsB_Rp.sum {ι : Type*} (s : Finset ι) (A0 : 0 ≤ A) (ω00 : ∀ x, 0 ≤ ω0 x) (Q : ι → (norm_Site 4 M → ℝ) → ℝ) (h : ∀ i ∈ s, ∃ k, lsB_Rp P S ω0 A U (Q i) k) :
    ∃ k, lsB_Rp P S ω0 (s.card * A) U (fun χ => ∑ i ∈ s, Q i χ) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [card_empty, Nat.cast_zero, zero_mul, sum_empty]; exact ⟨fun _ _ _ => 0, lsB_Rp.const le_rfl ω00 0⟩
  | insert i s hi ih =>
    obtain ⟨k, hk⟩ := h i (mem_insert_self _ _)
    obtain ⟨k', hk'⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    refine ⟨fun i x y => k i x y + k' i x y, ?_⟩
    · have := hk.add hk'
      rw [card_insert_of_notMem hi]
      have e : A + s.card * A = ((s.card + 1 : ℕ) : ℝ) * A := by push_cast; ring
      rw [e] at this
      simp only [sum_insert hi]
      exact this

/-- A constant moved from the density to the kernels. -/
theorem lsB_Rp.scale {c : ℝ} (hc : 0 ≤ c) (h : lsB_Rp P S (fun x => c * ω0 x) A U Q k) : lsB_Rp P S ω0 (c * A) U Q (fun i x y => c * k i x y) where
  sm := h.sm
  ev := h.ev
  k0 i x y := mul_nonneg hc (h.k0 i x y)
  k3 i x j := by simp only [mul_assoc]; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h.k3 i x j) hc
  k4 i j z := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.k4 i j z) hc)
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rep f H hf := by
    obtain ⟨c', h1, h2⟩ := h.rep f H hf
    refine ⟨c', h1, fun i β y => (h2 i β y).trans (le_of_eq ?_)⟩
    congr 1; exact sum_congr rfl fun x _ => by ring
  J2 χ hχ f H f' H' hf hf' := by
    refine (h.J2 χ hχ f H f' H' hf hf').trans (le_of_eq ?_)
    rw [mul_comm c A, mul_assoc]; congr 1; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
end rules

/-- The index of a list of differences. -/
def lsB_dil (P : ℕ) (l : List (Fin 4 × Bool)) : lsB_Di P := if h : l.length < P + 7 then ⟨⟨l.length, h⟩, l.get⟩ else ⟨0, Fin.elim0⟩
lemma lsB_dil_len {P : ℕ} {l : List (Fin 4 × Bool)} (h : l.length < P + 7) : ((lsB_dil P l).1 : ℕ) = l.length := by simp [lsB_dil, h]
lemma lsB_dil_ap {P M : ℕ} [NeZero M] {l : List (Fin 4 × Bool)} (h : l.length < P + 7) (χ : norm_Site 4 M → ℝ) (x) : lsB_ev (lsB_dil P l) x χ = mom_D l χ x := by
  rw [lsB_ev_ap, mom_diffs_eq]
  have : List.ofFn (lsB_dil P l).2 = l := by rw [lsB_dil, dite_eq_left h]; exact List.ofFn_get l
  rw [this]

/-- The estimates of the noise covariance that are used. -/
structure lsB_Gd {M : ℕ} [NeZero M] (Γ : Matrix (norm_Site 4 M) (norm_Site 4 M) ℝ) (S Cg R : ℝ) (lam : ℕ → ℝ) : Prop where
  l0 : ∀ e, 0 < lam e
  sm : ∀ (n : ℕ) (v : Fin (n + 1) → List (Fin 4 × Bool) × List (Fin 4 × Bool)), (∀ i, (v i).1.length + (v i).2.length ≤ 4) → ∀ x,
    ∑ y, ∏ i, |mom_DD Γ (v i).1 (v i).2 x y| ≤ Cg ^ (n + 1) * lam (∑ i, ((v i).1.length + (v i).2.length + 2)) ∧
    ∑ y, ∏ i, |mom_DD Γ (v i).1 (v i).2 y x| ≤ Cg ^ (n + 1) * lam (∑ i, ((v i).1.length + (v i).2.length + 2))
  rg : ∀ l l' : List (Fin 4 × Bool), l.length + l'.length ≤ 4 → ∀ x y, mom_DD Γ l l' x y ≠ 0 → (cov_len (y - x) : ℝ) ≤ R * S

theorem lsB_ct {P M : ℕ} [NeZero M] {S u : ℝ} {ω0 : norm_Site 4 M → ℝ} {U : Set (norm_Site 4 M → ℝ)} {Γ} {Cg R : ℝ} {lam : ℕ → ℝ} (G : lsB_Gd (M := M) Γ S Cg R lam)
    (ω00 : ∀ x, 0 ≤ ω0 x) (hS : 0 < S) (hu : 1 ≤ u) (Cg0 : 1 ≤ Cg)
    (hU : ∀ χ ∈ U, ∀ n ≤ P, ∀ (w : Fin n → Fin 4 × Bool) x, S ^ n * |norm_diffs w χ x| ≤ u / S)
    (i : Fin 33) (α : Fin (2 * i + 1 + 1) → lsB_Di P) (hα : ∀ l, ((α l).1 : ℕ) ≤ P) (σ : Fin (2 * i + 1 + 1) → Bool)
    {n : ℕ} (hn : n ≤ 2) (v : Fin (n + 1) → List (Fin 4 × Bool) × List (Fin 4 × Bool)) (hv : ∀ i, (v i).1.length + (v i).2.length ≤ 4) {K : ℝ} (K0 : 0 ≤ K)
    (cf : norm_Site 4 M → norm_Site 4 M → ℝ)
    (hc : ∀ a b, (cov_len (b - a) : ℝ) ≤ R * S → ∀ z, z = a ∨ z = b → |cf a b| * lam (∑ i, ((v i).1.length + (v i).2.length + 2)) * u ^ (2 * (i:ℕ)) ≤
      K * (S ^ (2 * (i:ℕ)) * S ^ (∑ l, ((α l).1 : ℕ)) * ω0 z)) :
    ∃ k, lsB_Rp P S ω0 (5000 * Real.exp (|R| / 100) * (K * Cg ^ 3)) U (lsB_tm α σ fun a b => cf a b * ∏ i, mom_DD Γ (v i).1 (v i).2 a b) k := by
  set e := ∑ i, ((v i).1.length + (v i).2.length + 2) with he
  have l0 := G.l0 e
  have hW : ∀ x, K * (Cg ^ (n + 1) * lam e) / lam e ≤ K * Cg ^ 3 := fun _ : ℕ => by
    rw [mul_div_assoc, mul_div_assoc, div_self l0.ne', mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Cg0 (by omega)) K0
  have hkey : ∀ a b, ∀ z, z = a ∨ z = b → |cf a b * ∏ i, mom_DD Γ (v i).1 (v i).2 a b| * u ^ (2 * (i:ℕ)) ≤
      S ^ (2 * (i:ℕ)) * S ^ (∑ l, ((α l).1 : ℕ)) * (ω0 z * (K * (∏ i, |mom_DD Γ (v i).1 (v i).2 a b|) / lam e)) := fun a b z hz => by
    rw [abs_mul, abs_prod]
    by_cases h : ∏ i, |mom_DD Γ (v i).1 (v i).2 a b| = 0
    · rw [h]; simp
    · have h1 : mom_DD Γ (v 0).1 (v 0).2 a b ≠ 0 := fun h0 => h (prod_eq_zero (mem_univ 0) (by rw [h0, abs_zero]))
      have h2 := hc a b (G.rg _ _ (hv 0) a b h1) z hz
      have h3 : 0 ≤ ∏ i, |mom_DD Γ (v i).1 (v i).2 a b| := prod_nonneg fun _ _ => abs_nonneg _
      set Z := ∏ i, |mom_DD Γ (v i).1 (v i).2 a b|
      calc _ = |cf a b| * lam e * u ^ (2 * (i:ℕ)) * (Z / lam e) := by field_simp
        _ ≤ K * (S ^ (2 * (i:ℕ)) * S ^ (∑ l, ((α l).1 : ℕ)) * ω0 z) * (Z / lam e) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
  refine ⟨_, lsB_tmRp ω00 hS hu hU α hα σ _ (fun a b => K * (∏ i, |mom_DD Γ (v i).1 (v i).2 a b|) / lam e) (fun a b => ?_) (by positivity)
    (fun a => ?_) (fun b => ?_) (R := R) (fun a b h => ?_) (fun a b => ⟨hkey a b a (Or.inl rfl), hkey a b b (Or.inr rfl)⟩)⟩
  · have : 0 ≤ ∏ i, |mom_DD Γ (v i).1 (v i).2 a b| := prod_nonneg fun _ _ => abs_nonneg _
    positivity
  · rw [← sum_div, ← mul_sum]
    exact le_trans (by gcongr; exact (G.sm n v hv a).1) (hW 0)
  · rw [← sum_div, ← mul_sum]
    exact le_trans (by gcongr; exact (G.sm n v hv b).2) (hW 0)
  · refine G.rg _ _ (hv 0) a b fun h0 => h ?_
    rw [prod_eq_zero (mem_univ 0) (by rw [h0, abs_zero])]; simp

section degrees
variable {P M : ℕ} [NeZero M] {S u : ℝ} {ω0 : norm_Site 4 M → ℝ} {U : Set (norm_Site 4 M → ℝ)} {Γ : Matrix (norm_Site 4 M) (norm_Site 4 M) ℝ} {Cg R : ℝ} {lam : ℕ → ℝ} (G : lsB_Gd (M := M) Γ S Cg R lam)
    (ω00 : ∀ x, 0 ≤ ω0 x) (hS : 0 < S) (hu : 1 ≤ u) (Cg0 : 1 ≤ Cg) (hP : 2 ≤ P)
    (hU : ∀ χ ∈ U, ∀ n ≤ P, ∀ (w : Fin n → Fin 4 × Bool) x, S ^ n * |norm_diffs w χ x| ≤ u / S)
    {n : ℕ} (hn : n ≤ 2) (v : Fin (n + 1) → List (Fin 4 × Bool) × List (Fin 4 × Bool)) (hv : ∀ i, (v i).1.length + (v i).2.length ≤ 4) {K : ℝ} (K0 : 0 ≤ K)
    (cf : norm_Site 4 M → norm_Site 4 M → ℝ)
include G ω00 hS hu Cg0 hP hU hn hv K0
theorem lsB_ct2 (l l' : List (Fin 4 × Bool)) (hl : l.length ≤ 2) (hl' : l'.length ≤ 2) (s s' : Bool)
    (hc : ∀ a b, (cov_len (b - a) : ℝ) ≤ R * S → ∀ z, z = a ∨ z = b → |cf a b| * lam (∑ i, ((v i).1.length + (v i).2.length + 2)) ≤
      K * (S ^ (l.length + l'.length) * ω0 z)) :
    ∃ k, lsB_Rp P S ω0 (5000 * Real.exp (|R| / 100) * (K * Cg ^ 3)) U (fun χ => ∑ a, ∑ b, cf a b * (∏ i, mom_DD Γ (v i).1 (v i).2 a b) *
      (mom_D l χ (if s then a else b) * mom_D l' χ (if s' then a else b))) k := by
  obtain ⟨k, hk⟩ := lsB_ct (P := P) (U := U) G ω00 hS hu Cg0 hU (0 : Fin 33) (![lsB_dil P l, lsB_dil P l'] : Fin 2 → lsB_Di P) (by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show ((lsB_dil P l).1 : ℕ) ≤ P; rw [lsB_dil_len (by omega)]; omega
    · show ((lsB_dil P l').1 : ℕ) ≤ P; rw [lsB_dil_len (by omega)]; omega) (![s, s'] : Fin 2 → Bool) hn v hv K0 cf (fun a b h z hz => by
    have h1 := hc a b h z hz
    have e : (∑ j : Fin 2, (((![lsB_dil P l, lsB_dil P l'] : Fin 2 → lsB_Di P) j).1 : ℕ)) = l.length + l'.length := by
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [lsB_dil_len (by omega), lsB_dil_len (by omega)]
    show _ ≤ K * (_ * S ^ (∑ j : Fin 2, (((![lsB_dil P l, lsB_dil P l'] : Fin 2 → lsB_Di P) j).1 : ℕ)) * _)
    rw [e]; simpa using h1)
  refine ⟨k, ?_⟩
  convert hk using 1
  funext χ
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1
  show _ = ∏ j : Fin 2, lsB_ev ((![lsB_dil P l, lsB_dil P l'] : Fin 2 → lsB_Di P) j) (lsB_pt (![s, s'] : Fin 2 → Bool) j a b) χ
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lsB_pt]
  rw [lsB_dil_ap (by omega), lsB_dil_ap (by omega)]; rfl

theorem lsB_ct4 (l l' : List (Fin 4 × Bool)) (hl : l.length ≤ 2) (hl' : l'.length ≤ 2) (s1 s2 s s' : Bool)
    (hc : ∀ a b, (cov_len (b - a) : ℝ) ≤ R * S → ∀ z, z = a ∨ z = b → |cf a b| * lam (∑ i, ((v i).1.length + (v i).2.length + 2)) * u ^ 2 ≤
      K * (S ^ 2 * S ^ (l.length + l'.length) * ω0 z)) :
    ∃ k, lsB_Rp P S ω0 (5000 * Real.exp (|R| / 100) * (K * Cg ^ 3)) U (fun χ => ∑ a, ∑ b, cf a b * (∏ i, mom_DD Γ (v i).1 (v i).2 a b) *
      (χ (if s1 then a else b) * χ (if s2 then a else b) * mom_D l χ (if s then a else b) * mom_D l' χ (if s' then a else b))) k := by
  have e0 : ((lsB_dil P []).1 : ℕ) = 0 := by rw [lsB_dil_len (by simp)]; rfl
  obtain ⟨k, hk⟩ := lsB_ct (P := P) (U := U) G ω00 hS hu Cg0 hU (1 : Fin 33) (![lsB_dil P [], lsB_dil P [], lsB_dil P l, lsB_dil P l'] : Fin 4 → lsB_Di P) (by
    intro j
    change Fin 4 at j
    fin_cases j
    · show ((lsB_dil P []).1 : ℕ) ≤ P; omega
    · show ((lsB_dil P []).1 : ℕ) ≤ P; omega
    · show ((lsB_dil P l).1 : ℕ) ≤ P; rw [lsB_dil_len (by omega)]; omega
    · show ((lsB_dil P l').1 : ℕ) ≤ P; rw [lsB_dil_len (by omega)]; omega) (![s1, s2, s, s'] : Fin 4 → Bool) hn v hv K0 cf (fun a b h z hz => by
    have h1 := hc a b h z hz
    have e : (∑ j : Fin 4, (((![lsB_dil P [], lsB_dil P [], lsB_dil P l, lsB_dil P l'] : Fin 4 → lsB_Di P) j).1 : ℕ)) = l.length + l'.length := by
      rw [Fin.sum_univ_four]
      show ((lsB_dil P []).1 : ℕ) + ((lsB_dil P []).1 : ℕ) + ((lsB_dil P l).1 : ℕ) + ((lsB_dil P l').1 : ℕ) = _
      rw [lsB_dil_len (l := l) (by omega), lsB_dil_len (l := l') (by omega), e0]; omega
    show _ ≤ K * (_ * S ^ (∑ j : Fin 4, (((![lsB_dil P [], lsB_dil P [], lsB_dil P l, lsB_dil P l'] : Fin 4 → lsB_Di P) j).1 : ℕ)) * _)
    rw [e]; exact h1)
  refine ⟨k, ?_⟩
  convert hk using 1
  funext χ
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1
  show _ = ∏ j : Fin 4, lsB_ev ((![lsB_dil P [], lsB_dil P [], lsB_dil P l, lsB_dil P l'] : Fin 4 → lsB_Di P) j) (lsB_pt (![s1, s2, s, s'] : Fin 4 → Bool) j a b) χ
  rw [Fin.prod_univ_four]
  show _ = lsB_ev (lsB_dil P []) (if s1 then a else b) χ * lsB_ev (lsB_dil P []) (if s2 then a else b) χ * lsB_ev (lsB_dil P l) (if s then a else b) χ * lsB_ev (lsB_dil P l') (if s' then a else b) χ
  rw [lsB_dil_ap (by simp), lsB_dil_ap (by simp), lsB_dil_ap (by omega), lsB_dil_ap (by omega)]; rfl

theorem lsB_ct6 
    (hc : ∀ a b, (cov_len (b - a) : ℝ) ≤ R * S → ∀ z, z = a ∨ z = b → |cf a b| * lam (∑ i, ((v i).1.length + (v i).2.length + 2)) * u ^ 4 ≤
      K * (S ^ 4 * ω0 z)) :
    ∃ k, lsB_Rp P S ω0 (5000 * Real.exp (|R| / 100) * (K * Cg ^ 3)) U (fun χ => ∑ a, ∑ b, cf a b * (∏ i, mom_DD Γ (v i).1 (v i).2 a b) *
      (χ a ^ 3 * χ b ^ 3)) k := by
  have e0 : ((lsB_dil P []).1 : ℕ) = 0 := by rw [lsB_dil_len (by simp)]; rfl
  obtain ⟨k, hk⟩ := lsB_ct (P := P) (U := U) G ω00 hS hu Cg0 hU (2 : Fin 33) (fun _ : Fin 6 => lsB_dil P []) (fun _ => by omega)
      (![true, true, true, false, false, false] : Fin 6 → Bool) hn v hv K0 cf (fun a b h z hz => by
    have h1 := hc a b h z hz
    show _ ≤ K * (_ * S ^ (∑ j : Fin 6, ((lsB_dil P []).1 : ℕ)) * _)
    rw [e0]; simpa using h1)
  refine ⟨k, ?_⟩
  convert hk using 1
  funext χ
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1
  show _ = ∏ j : Fin 6, lsB_ev (lsB_dil P []) (lsB_pt (![true, true, true, false, false, false] : Fin 6 → Bool) j a b) χ
  rw [Fin.prod_univ_six]
  simp only [lsB_dil_ap (P := P) (l := []) (by simp), mom_D_nil]
  show _ = χ a * χ a * χ a * χ b * χ b * χ b
  ring
end degrees
end Rg
