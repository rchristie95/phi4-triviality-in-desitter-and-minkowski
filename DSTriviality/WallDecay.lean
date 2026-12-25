module

public import DSTriviality.ExitLaw

/-!
# Decay near a wall

Lemma `lem:walldecay` of the paper, for every law that satisfies Lieb's inequality.  If the exit masses of the cubes satisfy `ph j (6 + 2^α)/8 ≤ 1 - η`, then the two-point function in a finite set `V` below
which there is a wall has an additional factor `(h/R)^α` for each of its two points, `h` the height above the wall and `R` the distance of the points.
* `avg_pow`: the average of `(A + s)^α` over the exit from a cube that touches the wall;
* `one_factor`: one factor, with a maximum principle in place of the iteration in the paper;
* `wall_decay`: both factors.  The heights may be measured from two different faces.  Cubes of radius at most `j0` are not used, at the price of a constant.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace DSTriviality.ExitG

open Current Flat
open Spin (Law gV gInf)
open GS (LiebLaw)
open Exit (bl mem_bl mem_cu ht ht_add flip_ap)

variable {ρ : Measure ℝ} {J : ℝ≥0}

section
variable (hρ : Law ρ)
include hρ

/-- A strict supersolution is an upper bound. -/
theorem maxp {V : Finset Z4} {u w : Z4 → ℝ} {R : Z4 → ℕ} (w0 : ∀ x ∈ V, 0 < w x)
    (o : ∀ x ∈ V, ∀ z, nrm z = R x → z + x ∉ V → 0 ≤ w (z + x) ∧ u (z + x) ≤ w (z + x))
    (h : ∀ x ∈ V, u x ≤ ∑ z ∈ zb (R x), E ρ J (R x) z * u (z + x))
    (k : ∀ x ∈ V, ∑ z ∈ zb (R x), E ρ J (R x) z * w (z + x) < w x) : ∀ x ∈ V, u x ≤ w x := by
  intro x₀ hx₀
  obtain ⟨x, hx, mx⟩ := exists_max_image V (fun x => u x / w x) ⟨x₀, hx₀⟩
  set K := u x / w x with hK
  by_cases K1 : K ≤ 1
  · exact (div_le_one (w0 _ hx₀)).1 ((mx x₀ hx₀).trans K1)
  exfalso
  have K1 := not_le.1 K1
  have st : ∑ z ∈ zb (R x), E ρ J (R x) z * u (z + x) ≤ K * ∑ z ∈ zb (R x), E ρ J (R x) z * w (z + x) := by
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    by_cases e : E ρ J (R x) z = 0
    · rw [e]; simp
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (E_nn hρ _ _)
    by_cases m : z + x ∈ V
    · exact (div_le_iff₀ (w0 _ m)).1 (mx _ m)
    · obtain ⟨p, q⟩ := o x hx z (E_supp e) m
      exact q.trans (le_mul_of_one_le_left p K1.le)
  have e : u x = K * w x := by rw [hK, div_mul_cancel₀ _ (w0 x hx).ne']
  have h1 := h x hx
  have h2 := mul_lt_mul_of_pos_left (k x hx) (zero_lt_one.trans K1)
  linarith

/-- The average over the exit from a cube that touches the wall. -/
lemma avg_pow {α : ℝ} (α0 : 0 < α) (α1 : α ≤ 1) {r : ℕ} (hr : 0 < r) (i : Fin 4) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {A : ℝ} (hA : (r : ℝ) ≤ A) :
    ∑ z ∈ zb r, E ρ J r z * (if σ * z i = -r then 0 else (A + (σ * z i : ℤ)) ^ α) ≤ A ^ α * (ph ρ J r * ((6 + 2 ^ α) / 8)) := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have A0 : 0 < A := r0.trans_le hA
  have p2 : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow (by norm_num) α0.le
  have p2' : (2 : ℝ) ^ α ≤ 2 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) α1
  have rz : (r : ℤ) ≠ 0 := by omega
  set T : Z4 → ℝ := fun z => if z i = σ * r then 1 else 0 with hT
  set B : Z4 → ℝ := fun z => if z i = -σ * r then 1 else 0 with hB
  set F : Z4 → ℝ := fun z => if z i = σ * r ∨ z i = -σ * r then 0 else α * ((σ * z i : ℤ) : ℝ) / A with hF
  have pt : ∀ z ∈ zb r, E ρ J r z * (if σ * z i = -r then 0 else (A + (σ * z i : ℤ)) ^ α) ≤ A ^ α * (E ρ J r z * 1 + E ρ J r z * F z + (2 ^ α - 1) * (E ρ J r z * T z) - E ρ J r z * B z) := fun z _ => by
    by_cases e : E ρ J r z = 0
    · rw [e]; simp
    have n := E_supp e
    have b : |σ * z i| ≤ r := by
      have := le_nrm z i
      rcases hσ with rfl | rfl <;> [skip; skip] <;> · rw [abs_le]; omega
    obtain ⟨b1, b2⟩ := abs_le.1 b
    have E0 := E_nn (J := J) hρ r z
    have key : (if σ * z i = -r then 0 else (A + (σ * z i : ℤ)) ^ α) ≤ A ^ α * (1 + F z + (2 ^ α - 1) * T z - B z) := by
      by_cases c1 : σ * z i = -r
      · have t1 : z i ≠ σ * r := by rcases hσ with rfl | rfl <;> omega
        have t2 : z i = -σ * r := by rcases hσ with rfl | rfl <;> omega
        simp only [hF, hT, hB]
        rw [ite_eq_left c1, ite_eq_left (Or.inr t2), ite_eq_right t1, ite_eq_left t2]; simp
      rw [ite_eq_right c1]
      have t2 : z i ≠ -σ * r := by rcases hσ with rfl | rfl <;> omega
      by_cases c2 : σ * z i = r
      · have t1 : z i = σ * r := by rcases hσ with rfl | rfl <;> omega
        simp only [hF, hT, hB]
        rw [ite_eq_left (Or.inl t1), ite_eq_left t1, ite_eq_right t2, c2, show A ^ α * (1 + 0 + (2 ^ α - 1) * 1 - 0) = 2 ^ α * A ^ α by ring, ← Real.mul_rpow (by norm_num) A0.le]
        push_cast
        exact Real.rpow_le_rpow (by positivity) (by linarith) α0.le
      · have t1 : z i ≠ σ * r := by rcases hσ with rfl | rfl <;> omega
        simp only [hF, hT, hB]
        rw [ite_eq_right (not_or.2 ⟨t1, t2⟩), ite_eq_right t1, ite_eq_right t2]
        have b1' : -(r : ℝ) ≤ ((σ * z i : ℤ) : ℝ) := by exact_mod_cast b1
        have s1 : -1 ≤ ((σ * z i : ℤ) : ℝ) / A := by rw [le_div_iff₀ A0]; linarith
        have q : A + ((σ * z i : ℤ) : ℝ) = A * (1 + ((σ * z i : ℤ) : ℝ) / A) := by field_simp
        rw [q, Real.mul_rpow A0.le (by linarith)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg A0.le _)
        refine (rpow_one_add_le_one_add_mul_self s1 α0.le α1).trans (le_of_eq ?_)
        ring
    calc _ ≤ E ρ J r z * (A ^ α * (1 + F z + (2 ^ α - 1) * T z - B z)) := mul_le_mul_of_nonneg_left key E0
      _ = _ := by ring
  refine (sum_le_sum pt).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg A0.le _)
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
  have o : ∑ z ∈ zb r, E ρ J r z * F z = 0 := sum_odd hρ i r fun z => by
    simp only [hF]
    rw [flip_ap, ite_eq_left rfl]
    by_cases c : z i = σ * r ∨ z i = -σ * r
    · rw [ite_eq_left c, ite_eq_left (by rcases c with c | c <;> [right; left] <;> rw [c] <;> ring), neg_zero]
    · rw [ite_eq_right c, ite_eq_right fun h => c (by rcases h with h | h <;> [right; left] <;> linarith)]
      push_cast; ring
  have tb : ∑ z ∈ zb r, E ρ J r z * B z = ∑ z ∈ zb r, E ρ J r z * T z := by
    rw [← sum_flip hρ i r B]
    refine sum_congr rfl fun z _ => ?_
    simp only [hB, hT]
    rw [flip_ap, ite_eq_left rfl]
    congr 1
    exact if_congr ⟨fun h => by linarith, fun h => by rw [h]; ring⟩ rfl rfl
  have f := face_ge (J := J) hρ (r := r) i hσ
  change _ ≤ ∑ z ∈ zb r, E ρ J r z * T z at f
  have m : ∑ z ∈ zb r, E ρ J r z * 1 = ph ρ J r := by simp only [mul_one]; rfl
  rw [o, tb, m]
  have := mul_le_mul_of_nonneg_left f (by linarith : (0 : ℝ) ≤ 2 - 2 ^ α)
  linarith

/-- **One factor.** -/
theorem one_factor (hL : LiebLaw ρ) {α η : ℝ} (α0 : 0 < α) (α1 : α ≤ 1) (η0 : 0 < η) (η1 : η ≤ 1) {j0 I : ℕ} (P : ∀ j, j0 < j → j ≤ I → ph ρ J j * ((6 + 2 ^ α) / 8) ≤ 1 - η)
    {V : Finset Z4} {i : Fin 4} {σ c : ℤ} (hσ : σ = 1 ∨ σ = -1) (hV : ∀ x ∈ V, 1 ≤ ht i σ c x) {x0 y : Z4} (h0 : x0 ∈ V) {R : ℕ} (hR : nrm (x0 - y) = R) (R0 : 0 < R) (RI : R ≤ 16 * I)
    {S : ℝ} (S0 : 0 < S) (hS : ∀ x ∈ V, 2 * nrm (x - x0) ≤ R → gg ρ J V x y ≤ S) :
    gg ρ J V x0 y ≤ S * (((ht i σ c x0 : ℝ) + j0) / (η / 16 * R)) ^ α := by
  have r0 : (0 : ℝ) < R := by exact_mod_cast R0
  have cR : 0 < η / 16 * R := by positivity
  set H : Z4 → ℝ := fun z => (ht i σ c z : ℝ) + j0 with hH
  set t : Z4 → ℝ := fun z => max ((nrm (z - x0) : ℝ) - R / 8) 0 with htd
  set w : Z4 → ℝ := fun z => if 1 ≤ ht i σ c z then S * ((H z + η * t z) / (η / 16 * R)) ^ α else 0 with hw
  have t0 : ∀ z, 0 ≤ t z := fun z => le_max_right _ _
  have H1 : ∀ z, 1 ≤ ht i σ c z → 1 ≤ H z := fun z h => by
    have : (1 : ℝ) ≤ ht i σ c z := by exact_mod_cast h
    have : (0 : ℝ) ≤ j0 := Nat.cast_nonneg _
    simp only [hH]; linarith
  have tx : t x0 = 0 := by
    simp only [htd]
    rw [sub_self, nrm_zero]
    exact max_eq_right (by push_cast; linarith)
  have wx : w x0 = S * (((ht i σ c x0 : ℝ) + j0) / (η / 16 * R)) ^ α := by simp only [hw]; rw [ite_eq_left (hV _ h0), tx, mul_zero, add_zero]
  rw [← wx]
  -- where the comparison is trivial
  have big : ∀ z ∈ V, (R : ℤ) ≤ 16 * (ht i σ c z + j0) ∨ R ≤ 4 * nrm (z - x0) → S ≤ w z := fun z hz h => by
    simp only [hw]
    rw [ite_eq_left (hV _ hz)]
    refine le_mul_of_one_le_right S0.le (Real.one_le_rpow ?_ α0.le)
    rw [one_le_div cR]
    have h1 := H1 z (hV _ hz)
    rcases h with h | h
    · have : (R : ℝ) ≤ 16 * H z := by simp only [hH]; exact_mod_cast h
      have k : η / 16 * R ≤ 1 / 16 * R := by gcongr
      have := mul_nonneg η0.le (t0 z)
      linarith
    · have : (R : ℝ) ≤ 4 * nrm (z - x0) := by exact_mod_cast h
      have k : (R : ℝ) / 8 ≤ t z := le_trans (by linarith) (le_max_left _ _)
      have := mul_le_mul_of_nonneg_left k η0.le
      have : 0 ≤ η * R := by positivity
      linarith
  set V' := V.filter fun z => 16 * (ht i σ c z + j0) < R ∧ 4 * nrm (z - x0) < R with hV'
  by_cases m : x0 ∈ V'
  swap
  · refine (hS _ h0 (by rw [sub_self, nrm_zero]; omega)).trans (big _ h0 (Or.inl ?_))
    by_contra k
    exact m (mem_filter.2 ⟨h0, not_le.1 k, by rw [sub_self, nrm_zero]; omega⟩)
  refine maxp (J := J) hρ (V := V') (u := fun x => gg ρ J V x y) (w := w) (R := fun x => (ht i σ c x + j0).toNat) (fun x hx => ?_) (fun x hx z hz hzx => ?_) (fun x hx => ?_) (fun x hx => ?_) x0 m
  · have hx := (mem_filter.1 hx).1
    simp only [hw]; rw [ite_eq_left (hV _ hx)]
    have := H1 x (hV _ hx)
    have := mul_nonneg η0.le (t0 x)
    exact mul_pos S0 (Real.rpow_pos_of_pos (div_pos (by linarith) cR) _)
  · obtain ⟨xV, x1, x2⟩ := mem_filter.1 hx
    have hx1 := hV _ xV
    have w0 : 0 ≤ w (z + x) := by
      simp only [hw]; split_ifs with h
      · have := H1 _ h
        have := mul_nonneg η0.le (t0 (z + x))
        exact mul_nonneg S0.le (Real.rpow_nonneg (div_nonneg (by linarith) cR.le) _)
      · exact le_rfl
    refine ⟨w0, ?_⟩
    by_cases k : z + x ∈ V
    · have n1 : nrm (z + x - x0) ≤ nrm z + nrm (x - x0) := by
        have := le_nrm_sub (z + x - x0) (x - x0)
        rwa [show z + x - x0 - (x - x0) = z by abel] at this
      refine (hS _ k ?_).trans (big _ k ?_)
      · omega
      · by_contra q
        rw [not_or, not_le, not_le] at q
        exact hzx (mem_filter.2 ⟨k, q⟩)
    · change gg ρ J V (z + x) y ≤ _
      rw [gg_out (Or.inl k)]; exact w0
  · obtain ⟨xV, x1, x2⟩ := mem_filter.1 hx
    have hx1 := hV _ xV
    refine step_out hρ hL V xV (by omega) fun h => ?_
    have h := mem_cu.1 h
    have n1 := le_nrm_sub (x0 - y) (x - y)
    rw [show x0 - y - (x - y) = x0 - x by abel, nrm_sub_comm x0 x, nrm_sub_comm x y] at n1
    omega
  · obtain ⟨xV, x1, x2⟩ := mem_filter.1 hx
    have hx1 := hV _ xV
    set r := (ht i σ c x + j0).toNat with hr
    have rr : (r : ℤ) = ht i σ c x + j0 := by omega
    have rr' : (r : ℝ) = H x := by simp only [hH]; exact_mod_cast rr
    have rp : 0 < r := by omega
    have h1 := H1 x hx1
    set a := H x + η * t x with ha
    have et := mul_nonneg η0.le (t0 x)
    have a0 : 0 < a := by linarith
    set A := a + η * r with hAd
    have Aa : A ≤ (1 + η) * a := by
      have : η * r ≤ η * a := mul_le_mul_of_nonneg_left (by rw [rr']; linarith) η0.le
      linarith
    have er : 0 ≤ η * r := by positivity
    have rA : (r : ℝ) ≤ A := by rw [rr']; linarith
    set k := S / (η / 16 * R) ^ α with hk
    have k0 : 0 < k := div_pos S0 (Real.rpow_pos_of_pos cR _)
    have wx : w x = k * a ^ α := by
      simp only [hw]; rw [ite_eq_left hx1, Real.div_rpow a0.le cR.le]; ring
    have st : ∑ z ∈ zb r, E ρ J r z * w (z + x) ≤ k * ∑ z ∈ zb r, E ρ J r z * (if σ * z i = -r then 0 else (A + (σ * z i : ℤ)) ^ α) := by
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      by_cases e : E ρ J r z = 0
      · rw [e]; simp
      have n := E_supp e
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (E_nn hρ _ _)
      have b : -(r : ℤ) ≤ σ * z i := by
        have := le_nrm z i
        rcases hσ with rfl | rfl <;> omega
      have ha' := ht_add i σ c z x
      have g0 : 0 ≤ k * (if σ * z i = -r then 0 else (A + (σ * z i : ℤ)) ^ α) := by
        refine mul_nonneg k0.le ?_
        split_ifs
        · exact le_rfl
        · have : -(r : ℝ) ≤ (σ * z i : ℤ) := by exact_mod_cast b
          exact Real.rpow_nonneg (by linarith) _
      by_cases h : 1 ≤ ht i σ c (z + x)
      · have ne : σ * z i ≠ -r := by omega
        simp only [hw]
        rw [ite_eq_left h, ite_eq_right ne]
        have h2 := H1 _ h
        have h3 := mul_nonneg η0.le (t0 (z + x))
        have e0 : ∀ X : ℝ, k * X = S * X / (η / 16 * R) ^ α := fun X => by rw [hk]; ring
        rw [Real.div_rpow (by linarith) cR.le, e0, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ α0.le) S0.le) (Real.rpow_nonneg cR.le _)
        have e1 : H (z + x) = H x + (σ * z i : ℤ) := by simp only [hH]; rw [ha']; push_cast; ring
        have n1 : nrm (z + x - x0) ≤ nrm z + nrm (x - x0) := by
          have := le_nrm_sub (z + x - x0) (x - x0)
          rwa [show z + x - x0 - (x - x0) = z by abel] at this
        have n1' : (nrm (z + x - x0) : ℝ) ≤ r + nrm (x - x0) := by rw [← n]; exact_mod_cast n1
        have e2 : t (z + x) ≤ t x + r := by
          refine max_le ?_ (add_nonneg (t0 x) (Nat.cast_nonneg r))
          have : (nrm (x - x0) : ℝ) - R / 8 ≤ t x := le_max_left _ _
          linarith
        have := mul_le_mul_of_nonneg_left e2 η0.le
        rw [e1]; linarith
      · have : w (z + x) = 0 := by simp only [hw]; exact ite_eq_right h
        rw [this]; exact g0
    refine st.trans_lt ?_
    rw [wx]
    refine mul_lt_mul_of_pos_left ?_ k0
    refine (avg_pow hρ α0 α1 rp i hσ rA).trans_lt ?_
    have p := P r (by omega) (by omega)
    have q : A ^ α ≤ (1 + η) * a ^ α := by
      refine (Real.rpow_le_rpow (by linarith) Aa α0.le).trans ?_
      rw [Real.mul_rpow (by linarith) a0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg a0.le _)
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + η) α1
    have aa := Real.rpow_pos_of_pos a0 α
    have ph0 : 0 ≤ ph ρ J r * ((6 + 2 ^ α) / 8) := mul_nonneg (ph_nn hρ r) (by positivity)
    calc _ ≤ (1 + η) * a ^ α * (1 - η) := mul_le_mul q p ph0 (by positivity)
      _ = a ^ α - η ^ 2 * a ^ α := by ring
      _ < _ := by have : 0 < η ^ 2 * a ^ α := by positivity
                  linarith

end

/-- `min(1, h/R)^α`. -/
noncomputable def mf (α h R : ℝ) : ℝ := (min 1 (h / R)) ^ α

lemma mf_pos {α h R : ℝ} (h0 : 0 < h) (R0 : 0 < R) : 0 < mf α h R := Real.rpow_pos_of_pos (lt_min one_pos (div_pos h0 R0)) _

/-- A factor `k ≥ 1` in the height. -/
lemma mf_scale {α h R k : ℝ} (α0 : 0 < α) (α1 : α ≤ 1) (h0 : 0 < h) (R0 : 0 < R) (k1 : 1 ≤ k) : mf α (k * h) R ≤ k * mf α h R := by
  have k0 : 0 < k := by linarith
  have p : 0 < h / R := div_pos h0 R0
  have a : min 1 (k * h / R) ≤ k * min 1 (h / R) := by
    rw [mul_min_of_nonneg _ _ k0.le, mul_one, mul_div_assoc]
    exact min_le_min_right _ k1
  unfold mf
  refine (Real.rpow_le_rpow (le_min zero_le_one (by positivity)) a α0.le).trans ?_
  rw [Real.mul_rpow k0.le (le_min zero_le_one p.le)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_min zero_le_one p.le) _)
  simpa using Real.rpow_le_rpow_of_exponent_le k1 α1

lemma mf_mono {α h h' R : ℝ} (α0 : 0 < α) (h0 : 0 < h) (R0 : 0 < R) (hh : h ≤ h') : mf α h R ≤ mf α h' R :=
  Real.rpow_le_rpow (le_min zero_le_one (div_pos h0 R0).le) (min_le_min_left _ (div_le_div_of_nonneg_right hh R0.le)) α0.le

section
variable (hρ : Law ρ) (hL : LiebLaw ρ)
include hρ hL

/-- One factor in the form of the paper. -/
lemma one_min {α η : ℝ} (α0 : 0 < α) (α1 : α ≤ 1) (η0 : 0 < η) (η1 : η ≤ 1) {j0 I : ℕ} (P : ∀ j, j0 < j → j ≤ I → ph ρ J j * ((6 + 2 ^ α) / 8) ≤ 1 - η)
    {V : Finset Z4} {i : Fin 4} {σ c : ℤ} (hσ : σ = 1 ∨ σ = -1) (hV : ∀ x ∈ V, 1 ≤ ht i σ c x) {x0 y : Z4} (h0 : x0 ∈ V) {R : ℕ} (hR : nrm (x0 - y) = R) (R0 : 0 < R) (RI : R ≤ 16 * I)
    {S : ℝ} (S0 : 0 < S) (hS : ∀ x ∈ V, 2 * nrm (x - x0) ≤ R → gg ρ J V x y ≤ S) :
    gg ρ J V x0 y ≤ S * (16 / η * (1 + j0) * mf α (ht i σ c x0) R) := by
  have r0 : (0 : ℝ) < R := by exact_mod_cast R0
  have a1 : 1 ≤ 16 / η := by rw [le_div_iff₀ η0]; linarith
  have h1 : (1 : ℝ) ≤ ht i σ c x0 := by exact_mod_cast hV _ h0
  have j : (0 : ℝ) ≤ j0 := Nat.cast_nonneg _
  have k1 : 1 ≤ 16 / η * (1 + j0) := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mf_scale α0 α1 (by linarith) r0 k1) S0.le)
  unfold mf
  rcases le_total 1 (16 / η * (1 + j0) * (ht i σ c x0) / R) with h | h
  · rw [min_eq_left h, Real.one_rpow, mul_one]
    exact hS _ h0 (by rw [sub_self, nrm_zero]; omega)
  · rw [min_eq_right h]
    refine (one_factor hρ hL α0 α1 η0 η1 P hσ hV h0 hR R0 RI S0 hS).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ α0.le) S0.le)
    rw [show ((ht i σ c x0 : ℝ) + j0) / (η / 16 * R) = 16 / η * (ht i σ c x0 + j0) / R by field_simp]
    refine div_le_div_of_nonneg_right ?_ r0.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- **Decay near a wall**, with both factors. -/
theorem wall_decay {C : ℝ} (C1 : 1 ≤ C) {V : Finset Z4} (ir : ∀ x y, x ≠ y → gg ρ J V x y ≤ C / (nrm (x - y) : ℝ) ^ 2)
    {α η : ℝ} (α0 : 0 < α) (α1 : α ≤ 1) (η0 : 0 < η) (η1 : η ≤ 1) {j0 I : ℕ} (P : ∀ j, j0 < j → j ≤ I → ph ρ J j * ((6 + 2 ^ α) / 8) ≤ 1 - η)
    {i i' : Fin 4} {σ σ' c c' : ℤ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (hV : ∀ x ∈ V, 1 ≤ ht i σ c x) (hV' : ∀ x ∈ V, 1 ≤ ht i' σ' c' x)
    {x y : Z4} (hx : x ∈ V) (hy : y ∈ V) {R : ℕ} (hR : nrm (x - y) = R) (R0 : 0 < R) (RI : R ≤ 8 * I) :
    gg ρ J V x y ≤ 32 * C * (16 / η * (1 + j0)) ^ 2 / (R : ℝ) ^ 2 * mf α (ht i σ c x) R * mf α (ht i' σ' c' y) R := by
  have r0 : (0 : ℝ) < R := by exact_mod_cast R0
  have C0 : 0 < C := by linarith
  have h1 : (0 : ℝ) < ht i' σ' c' y := by exact_mod_cast (hV' _ hy)
  set K := 16 / η * (1 + (j0 : ℝ)) with hK
  have K0 : 0 < K := by positivity
  -- the factor of `y`
  have first : ∀ z ∈ V, 2 * nrm (z - x) ≤ R → gg ρ J V z y ≤ 16 * C / (R : ℝ) ^ 2 * (K * (2 * mf α (ht i' σ' c' y) R)) := fun z hz hzx => by
    set R' := nrm (z - y) with hR'
    have n1 := le_nrm_sub (x - y) (z - y)
    rw [show x - y - (z - y) = x - z by abel, nrm_sub_comm x z] at n1
    have n2 := le_nrm_sub (z - y) (x - y)
    rw [show z - y - (x - y) = z - x by abel] at n2
    have q1 : R ≤ 2 * R' := by omega
    have q1' : (R : ℝ) ≤ 2 * R' := by exact_mod_cast q1
    have r0' : (0 : ℝ) < R' := by linarith
    have key := one_min (J := J) hρ hL α0 α1 η0 η1 P hσ' hV' (x0 := y) (y := z) hy (R := R') (nrm_sub_comm y z) (by omega) (by omega) (S := 4 * C / (R' : ℝ) ^ 2) (by positivity) fun v hv hvy => by
      have n3 := le_nrm_sub (z - y) (v - y)
      rw [show z - y - (v - y) = z - v by abel, nrm_sub_comm z v] at n3
      have q3 : (R' : ℝ) ≤ 2 * nrm (v - z) := by exact_mod_cast (by omega : R' ≤ 2 * nrm (v - z))
      have ne : v ≠ z := fun e => by rw [e, sub_self, nrm_zero] at q3; norm_num at q3; linarith
      refine (ir v z ne).trans ?_
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      have := pow_le_pow_left₀ r0'.le q3 2
      nlinarith
    rw [gg_symm]
    refine key.trans ?_
    have b1 : 4 * C / (R' : ℝ) ^ 2 ≤ 16 * C / (R : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ r0.le q1' 2
      nlinarith
    have b2 : mf α (ht i' σ' c' y) R' ≤ 2 * mf α (ht i' σ' c' y) R := by
      refine le_trans ?_ (mf_scale α0 α1 h1 r0 (by norm_num : (1 : ℝ) ≤ 2))
      refine Real.rpow_le_rpow (le_min zero_le_one (by positivity)) (min_le_min_left _ ?_) α0.le
      rw [div_le_div_iff₀ r0' r0]
      nlinarith
    exact mul_le_mul b1 (mul_le_mul_of_nonneg_left b2 K0.le) (mul_nonneg K0.le (mf_pos h1 r0').le) (by positivity)
  have m1 := mf_pos (α := α) h1 r0
  refine (one_min (J := J) hρ hL α0 α1 η0 η1 P hσ hV hx hR R0 (by omega) (by positivity) first).trans (le_of_eq ?_)
  ring

end

end DSTriviality.ExitG
