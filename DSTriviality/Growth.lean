module

public import DSTriviality.AddBonds
public import DSTriviality.UrsellPhi
public import DSTriviality.PhiMoments
public import DSTriviality.StatementGrowth

/-!
# A lower bound for the growth of the two-point function in the mass

Proposition `prop:growth` of the paper.  With `T_u(x,y) = ½ ⟨φ_x φ_y; φ_u²⟩`, on a finite set,

`G(x,u) G(u,y) ≤ T_u(x,y) + 12 ∑_k λ_k G(k,u)² T_k(x,y)`.

* `growth_cr`: the inequality for Ising spins (after Aizenman and Graham).  The weight of "`x` is joined to `u`, `y` to `v`, and the two clusters are disjoint" is
  `av K u x v y`.
* `growth_blk`: the sum over blocks of Ising spins, without any error term left out.
* `growth_hom`: the limit of large blocks, for one coefficient `l` of `φ⁴`.
* `FlatTriviality.growth`: the statement of the paper, by the change of variables `φ_x = λ_x^{-1/4} ψ_x`.  The masses go into the diagonal of the couplings.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Current

variable {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0)

/-! ### Ising spins -/

lemma ep_comm (A C : S → ZMod 2) (h : (Sym2 S → ℕ) → ℝ≥0∞) : ep K A C (fun n n' => h (n + n')) = ep K C A fun n n' => h (n + n') := by
  unfold ep
  rw [pr_comm]
  simp only [add_comm]

/-- The Simon–Lieb inequality off a set `T`. -/
lemma lieb_off (T : Finset S) {y : S} (hy : y ∉ T) (v : S) :
    cr K (dl y + dl v) ≤ cT K T (dl y + dl v) + ∑ l ∈ T, ∑ k, K s(k, l) * (cT K T (dl y + dl k) * cr K (dl l + dl v)) := by
  classical
  set K₂ : Sym2 S → ℝ≥0 := fun e => if e ∈ touch T then K e else 0 with hK₂
  have sum : (fun e => Kof K (touch T) e + K₂ e) = K := by
    ext e; simp only [Kof, hK₂]; split_ifs <;> simp
  have e : ∀ A, cr (Kof K (touch T)) A = cT K T A := fun A => by unfold cT cr; rw [Z_Kof_empty, Z_Kof_empty]
  have h := add_cr (Kof K (touch T)) K₂ y v
  rw [sum] at h
  simp only [e] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [sum_comm, ← sum_subset (subset_univ T)]
  · refine sum_le_sum fun l _ => sum_le_sum fun k _ => ?_
    gcongr
    simp only [hK₂]; split_ifs <;> simp
  · intro l _ hl
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ T
    · have : cT K T (dl y + dl k) = 0 := by
        unfold cT
        have : Z inc K (touch T) (dl y + dl k) = 0 := by
          refine tsum_eq_zero_iff.2 fun n => ite_eq_right fun ⟨h0, hs⟩ => ?_
          have h1 : (dl y + dl k : S → ZMod 2) k = 1 := by
            have : k ≠ y := fun h => hy (h ▸ hk)
            simp [dl, this]
          rw [← hs, src_apply, sum_eq_zero] at h1
          · exact zero_ne_one h1
          · intro e _
            by_cases he : k ∈ e
            · rw [h0 e (mem_touch.2 ⟨k, hk, he⟩), zero_smul]
            · rw [inc_off he, smul_zero]
        rw [this, ENNReal.zero_div]
      rw [this, zero_mul, mul_zero]
    · have : s(k, l) ∉ touch T := fun h => by
        obtain ⟨a, ha, hm⟩ := mem_touch.1 h
        rcases Sym2.mem_iff.1 hm with rfl | rfl
        · exact hk ha
        · exact hl ha
      simp [hK₂, this]

open Classical in
/-- `y` is joined to `k` off the cluster of `x`, which contains `l` and `u`. -/
lemma two_cl (x y u k l : S) :
    ep K (dl u + dl x) (dl k + dl y) (fun n n' => (if con (pos univ (n + n')) x y then 0 else 1) * if con (pos univ (n + n')) x l then 1 else 0)
      ≤ cr K (dl l + dl u) * av K l x k y := by
  rw [tog K x l (dl u + dl x) (dl k + dl y) fun m => if con (pos univ m) x y then 0 else 1]
  have e1 : (dl u + dl x + (dl x + dl l) : S → ZMod 2) = dl l + dl u := by
    have : (dl u + dl x + (dl x + dl l) : S → ZMod 2) = (dl x + dl x) + (dl l + dl u) := by abel
    rw [this, two, zero_add]
  have e2 : (dl k + dl y + (dl x + dl l) : S → ZMod 2) = dl k + dl y + (dl l + dl x) := by abel
  rw [e1, e2]
  set 𝒟 : Finset (Finset S) := {T | x ∉ T ∧ l ∉ T} with h𝒟
  have ev1 : ∀ m : Sym2 S → ℕ, ((if con (pos univ m) x y then 0 else 1) * if con (pos univ m) x l then 1 else 0 : ℝ≥0∞) ≤ ∑ T ∈ 𝒟, if cl y m = T then 1 else 0 := fun m => by
    rw [sum_ite_eq]
    by_cases a : con (pos univ m) x y
    · simp [a]
    by_cases b : con (pos univ m) x l
    · have : cl y m ∈ 𝒟 := by
        simp only [h𝒟, mem_filter, mem_univ, true_and, mem_cl]
        exact ⟨fun h => a (con_symm h), fun h => a (b.trans (con_symm h))⟩
      simp [a, b, this]
    · simp [b]
  have ev2 : ∀ m : Sym2 S → ℕ, (∑ T ∈ 𝒟, if cl y m = T then 1 else 0 : ℝ≥0∞) ≤ if con (pos univ m) x y then 0 else 1 := fun m => by
    rw [sum_ite_eq]
    by_cases a : con (pos univ m) x y
    · have : cl y m ∉ 𝒟 := by
        simp only [h𝒟, mem_filter, mem_univ, true_and, mem_cl, not_and_or, not_not]
        exact Or.inl (con_symm a)
      simp [a, this]
    · simp only [a, ite_false]; split_ifs <;> simp
  have z : ∀ T ∈ 𝒟, ∀ a ∈ T, (dl l + dl x : S → ZMod 2) a = 0 := fun T hT a ha => by
    have m := (mem_filter.1 hT).2
    have h1 : a ≠ l := fun h => m.2 (h ▸ ha)
    have h2 : a ≠ x := fun h => m.1 (h ▸ ha)
    simp [dl, h1, h2]
  calc _ ≤ ep K (dl l + dl u) (dl k + dl y + (dl l + dl x)) (fun n n' => ∑ T ∈ 𝒟, if cl y (n + n') = T then 1 else 0) :=
        ep_mono K fun n n' _ _ => ev1 (n + n')
    _ = ∑ T ∈ 𝒟, ep K (dl k + dl y + (dl l + dl x)) (dl l + dl u) (fun n n' => if cl y (n + n') = T then 1 else 0) := by
        rw [ep_sum]; exact sum_congr rfl fun T _ => ep_comm K _ _ fun m => if cl y m = T then 1 else 0
    _ ≤ ∑ T ∈ 𝒟, cr K (dl l + dl u) * ep K (dl k + dl y) (dl l + dl x) (fun n n' => if cl y (n + n') = T then 1 else 0) := by
        refine sum_le_sum fun T hT => ?_
        have hl : l ∉ T := (mem_filter.1 hT).2.2
        have b := ep_cluster K k y (T := T) (A := 0) (B := dl l + dl x) (fun _ _ => rfl) (z T hT)
        rw [add_zero, cT_zero, one_mul] at b
        rw [b]
        by_cases hu : u ∈ T
        · have : ep K (dl k + dl y + (dl l + dl x)) (dl l + dl u) (fun n n' => if cl y (n + n') = T then 1 else 0) = 0 := by
            unfold ep
            rw [show pr inc K (dl k + dl y + (dl l + dl x)) (dl l + dl u) (fun n n' => if cl y (n + n') = T then 1 else 0) = 0 from ?_, ENNReal.zero_div]
            refine tsum_eq_zero_iff.2 fun p => ?_
            by_cases h1 : src inc p.2 = dl l + dl u
            · have : cl y (p.1 + p.2) ≠ T := fun q => by
                have := src_cl (n := p.2) (fun e => Nat.le_add_left _ _) q
                rw [h1] at this
                simp only [Pi.add_apply, sum_add_distrib, dl_out hl, dl_in hu] at this
                exact absurd this (by decide)
              simp [this]
            · simp [h1]
          rw [this]; exact zero_le
        · have zu : ∀ a ∈ T, (dl l + dl u : S → ZMod 2) a = 0 := fun a ha => by
            have h1 : a ≠ l := fun h => hl (h ▸ ha)
            have h2 : a ≠ u := fun h => hu (h ▸ ha)
            simp [dl, h1, h2]
          rw [ep_cluster K k y (z T hT) zu]
          calc _ ≤ ell K k y T * (cT K T (dl l + dl x) * cr K (dl l + dl u)) := by gcongr; exact cT_le K T _
            _ = _ := by ring
    _ = cr K (dl l + dl u) * ep K (dl k + dl y) (dl l + dl x) (fun n n' => ∑ T ∈ 𝒟, if cl y (n + n') = T then 1 else 0) := by rw [ep_sum, mul_sum]
    _ ≤ cr K (dl l + dl u) * ep K (dl k + dl y) (dl l + dl x) (fun n n' => if con (pos univ (n + n')) x y then 0 else 1) :=
        mul_le_mul_right (ep_mono K fun n n' _ _ => ev2 (n + n')) _
    _ = _ := by rw [ep_comm K _ _ fun m => if con (pos univ m) x y then 0 else 1]; rfl

open Classical in
/-- **The inequality for Ising spins.** -/
theorem growth_cr (x y u v : S) :
    cr K (dl u + dl x) * cr K (dl v + dl y) ≤ av K u x v y
      + ∑ l, ∑ k, K s(k, l) * (cr K (dl l + dl u) * cr K (dl l + dl v) * av K l x k y)
      + cr K (dl x + dl y) * cr K (dl y + dl u) * cr K (dl y + dl v) := by
  set ZZ := Z inc K ∅ 0 * Z inc K ∅ 0
  set 𝒟 : Finset (Finset S) := {T | y ∉ T} with h𝒟
  -- the part with `y` in the cluster of `x`
  have h2 : ep K (dl u + dl x) 0 (fun n n' => if con (pos univ (n + n')) x y then 1 else 0) ≤ cr K (dl y + dl u) * cr K (dl x + dl y) := by
    have t := tog K x y (dl u + dl x) 0 fun _ => 1
    simp only [one_mul] at t
    rw [t, show (dl u + dl x + (dl x + dl y) : S → ZMod 2) = dl y + dl u by
      have : (dl u + dl x + (dl x + dl y) : S → ZMod 2) = (dl x + dl x) + (dl y + dl u) := by abel
      rw [this, two, zero_add], zero_add, ← ep_one]
    exact ep_mono K fun _ _ _ _ => by split_ifs <;> simp
  have spl := ep_compl K (dl u + dl x) 0 fun n n' => con (pos univ (n + n')) x y
  rw [cr_zero, mul_one] at spl
  have cl1 : ∀ m : Sym2 S → ℕ, (if con (pos univ m) x y then 0 else 1 : ℝ≥0∞) = ∑ T ∈ 𝒟, if cls {x} m = T then 1 else 0 := fun m => by
    rw [sum_ite_eq]
    have : cls {x} m ∈ 𝒟 ↔ ¬ con (pos univ m) x y := by simp [h𝒟, mem_cls]
    by_cases k : con (pos univ m) x y <;> simp [this, k]
  set L : Finset S → ℝ≥0∞ := fun T => LS K {x} T (dl u + dl x) 0 / ZZ with hL
  have h1 : ep K (dl u + dl x) 0 (fun n n' => if con (pos univ (n + n')) x y then 0 else 1) = ∑ T ∈ 𝒟, L T := by
    simp only [cl1]; rw [ep_sum]; rfl
  -- a second pair of sources off the cluster
  have cond : ∀ (c : S) (T : Finset S), y ∉ T → L T * cT K T (dl c + dl y) = ep K (dl u + dl x) (dl c + dl y) fun n n' => if cls {x} (n + n') = T then 1 else 0 := fun c T hT => by
    change _ = LS K {x} T _ _ / ZZ
    rw [LS_snd K {x} (good_pair hT c), ENNReal.mul_div_right_comm]
  have main : (∑ T ∈ 𝒟, L T) * cr K (dl v + dl y) ≤ av K u x v y
      + ∑ l, ∑ k, K s(k, l) * (cr K (dl l + dl u) * cr K (dl l + dl v) * av K l x k y) := by
    rw [sum_mul]
    calc _ ≤ ∑ T ∈ 𝒟, (L T * cT K T (dl v + dl y) + ∑ l, ∑ k, K s(k, l) * cr K (dl l + dl v) * ((L T * cT K T (dl k + dl y)) * if l ∈ T then 1 else 0)) := by
          refine sum_le_sum fun T hT => ?_
          have li := lieb_off K T (mem_filter.1 hT).2 v
          rw [add_comm (dl y) (dl v)] at li
          refine (mul_le_mul_right li _).trans ?_
          rw [mul_add]
          refine add_le_add le_rfl (le_of_eq ?_)
          rw [mul_sum, ← sum_subset (subset_univ T)]
          · refine sum_congr rfl fun l hl => ?_
            rw [mul_sum]
            refine sum_congr rfl fun k _ => ?_
            rw [ite_eq_left hl, add_comm (dl y) (dl k)]; ring
          · intro l _ hl
            exact sum_eq_zero fun k _ => by rw [ite_eq_right hl, mul_zero, mul_zero]
      _ = ep K (dl u + dl x) (dl v + dl y) (fun n n' => ∑ T ∈ 𝒟, if cls {x} (n + n') = T then 1 else 0)
          + ∑ l, ∑ k, K s(k, l) * cr K (dl l + dl v) * ep K (dl u + dl x) (dl k + dl y) (fun n n' => (if con (pos univ (n + n')) x y then 0 else 1) * if con (pos univ (n + n')) x l then 1 else 0) := by
          rw [sum_add_distrib, ep_sum]
          congr 1
          · exact sum_congr rfl fun T hT => cond v T (mem_filter.1 hT).2
          · rw [sum_comm]
            refine sum_congr rfl fun l _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun k _ => ?_
            rw [← mul_sum]
            congr 1
            have : ∀ n n' : Sym2 S → ℕ, ((if con (pos univ (n + n')) x y then 0 else 1) * if con (pos univ (n + n')) x l then 1 else 0 : ℝ≥0∞)
                = ∑ T ∈ 𝒟, (if l ∈ T then 1 else 0) * if cls {x} (n + n') = T then 1 else 0 := fun n n' => by
              rw [cl1, sum_mul]
              refine sum_congr rfl fun T _ => ?_
              by_cases q : cls {x} (n + n') = T
              · have : l ∈ T ↔ con (pos univ (n + n')) x l := by rw [← q]; simp [mem_cls]
                simp [q, this]
              · simp [q]
            simp only [this]
            rw [ep_sum]
            refine sum_congr rfl fun T hT => ?_
            rw [ep_mulc, cond k T (mem_filter.1 hT).2, mul_comm]
      _ ≤ _ := by
          refine add_le_add (le_of_eq ?_) (sum_le_sum fun l _ => sum_le_sum fun k _ => ?_)
          · simp only [← cl1]; rfl
          · calc _ ≤ K s(k, l) * cr K (dl l + dl v) * (cr K (dl l + dl u) * av K l x k y) := mul_le_mul_right (two_cl K x y u k l) _
              _ = _ := by ring
  rw [← spl, h1, add_mul, add_comm]
  refine add_le_add main ?_
  rw [add_comm (dl y) (dl v), mul_comm (cr K (dl x + dl y))]
  exact mul_le_mul_left h2 _

end DSTriviality.Current

/-! ### Blocks -/

namespace DSTriviality.Current

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} (K : Sym2 (V × Fin b) → ℝ≥0) (Q : ℝ≥0)

/-- The sum of `av` over four blocks. -/
noncomputable def SB (l x k y : V) : ℝ≥0∞ := ∑ n, ∑ i, ∑ m, ∑ j, (Q : ℝ≥0∞) ^ 4 * av K (l, n) (x, i) (k, m) (y, j)

lemma SB_le (l x k y : V) : SB K Q l x k y ≤ GG K Q l x * GG K Q k y := by
  classical
  have : GG K Q l x * GG K Q k y = ∑ n, ∑ i, ∑ m, ∑ j, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (l, n) + dl (x, i)) * cr K (dl (k, m) + dl (y, j))) := by
    unfold GG
    simp only [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [this]
  unfold SB
  gcongr
  rw [← ep_one]
  exact ep_mono K fun _ _ _ _ => by split_ifs <;> simp

lemma GG_top (x y : V) : GG K Q x y ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (cr_top K _)

section sums
variable {α β : Type*} [Fintype α] [Fintype β]

lemma sum_pq (f g : α → α → ℝ≥0∞) : ∑ i : α, ∑ j : α, ∑ k : α, ∑ l : α, f j l * g i k = (∑ j, ∑ l, f j l) * ∑ i, ∑ k, g i k := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, sum_mul_sum]

lemma sum_pr (f g : α → α → ℝ≥0∞) : ∑ i, ∑ j, ∑ k, ∑ l, f j k * g i l = (∑ j, ∑ k, f j k) * ∑ i, ∑ l, g i l := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by rw [sum_mul_sum]

lemma sum_out (F : α → α → α → α → β → ℝ≥0∞) : ∑ p, ∑ i, ∑ q, ∑ j, ∑ l, F p i q j l = ∑ l, ∑ p, ∑ i, ∑ q, ∑ j, F p i q j l :=
  (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans sum_comm).trans sum_comm

end sums

/-- `SB` on the diagonal is half of `⟨φ_x φ_y; φ_u²⟩`. -/
lemma SB_diag (u x y : V) : GS.F4 K Q u x u y = GG K Q x y * GG K Q u u + 2 * SB K Q u x u y := by
  classical
  have q1 : GG K Q u x * GG K Q u y = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (u, i) + dl (x, j)) * cr K (dl (u, k) + dl (y, l))) := by
    unfold GG
    simp only [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have q2 : GG K Q x y * GG K Q u u = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (x, j) + dl (y, l)) * cr K (dl (u, i) + dl (u, k))) := by
    unfold GG
    rw [← sum_pq]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have q3 : GG K Q u x * GG K Q u y = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (x, j) + dl (u, k)) * cr K (dl (u, i) + dl (y, l))) := by
    rw [GG_symm K Q u x]
    unfold GG
    rw [← sum_pr]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  refine (ENNReal.add_right_inj (ENNReal.mul_ne_top (GG_top K Q u x) (GG_top K Q u y))).1 ?_
  calc GG K Q u x * GG K Q u y + GS.F4 K Q u x u y
      = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (u, i) + dl (x, j)) * cr K (dl (u, k) + dl (y, l)) + cr K (dl (u, i) + dl (x, j) + (dl (u, k) + dl (y, l)))) := by
        rw [q1]; unfold GS.F4; simp only [mul_add, sum_add_distrib]
    _ = (GG K Q x y * GG K Q u u + GG K Q u x * GG K Q u y) + 2 * SB K Q u x u y := by
        rw [q2, q3]; unfold SB
        have e : ∀ i j k l, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (u, i) + dl (x, j)) * cr K (dl (u, k) + dl (y, l)) + cr K (dl (u, i) + dl (x, j) + (dl (u, k) + dl (y, l))))
            = (Q : ℝ≥0∞) ^ 4 * (cr K (dl (x, j) + dl (y, l)) * cr K (dl (u, i) + dl (u, k))) + (Q : ℝ≥0∞) ^ 4 * (cr K (dl (x, j) + dl (u, k)) * cr K (dl (u, i) + dl (y, l)))
              + 2 * ((Q : ℝ≥0∞) ^ 4 * av K (u, i) (x, j) (u, k) (y, l)) := fun i j k l => by rw [av_eq]; ring
        simp only [e, sum_add_distrib]
        congr 1
        simp only [mul_sum]
    _ = _ := by ring

variable {K}

/-- **The inequality for blocks.** -/
theorem growth_GG (hK : Exch K) {θ : ℝ≥0} {J : V → V → ℝ≥0} (hJ : ∀ p q : V × Fin b, K s(p, q) ≤ (if p.1 = q.1 then θ else 0) + J p.1 q.1 * Q ^ 2) (x y u : V) :
    (b * Q ^ 2 : ℝ≥0∞) ^ 2 * (GG K Q u x * GG K Q u y) ≤ (b * Q ^ 2 : ℝ≥0∞) ^ 2 * SB K Q u x u y + θ * ∑ l, GG K Q u l ^ 2 * SB K Q l x l y
      + Q ^ 2 * (∑ l, ∑ k, J k l * (GG K Q u l ^ 2 * (GG K Q l x * GG K Q k y)) + GG K Q x y * GG K Q u y ^ 2) := by
  classical
  set N : ℝ≥0∞ := b * Q ^ 2 with hN
  have ro : ∀ (l : V) n, N * ∑ p, cr K (dl (l, n) + dl (u, p)) = GG K Q u l := fun l n => by
    rw [← row Q hK u l n, hN]
    exact congrArg _ (sum_congr rfl fun p _ => by rw [add_comm])
  -- the left side
  have q1 : GG K Q u x * GG K Q u y = ∑ p, ∑ i, ∑ q, ∑ j, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (u, p) + dl (x, i)) * cr K (dl (u, q) + dl (y, j))) := by
    unfold GG
    simp only [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  -- two sums over the block of `u`
  have two' : ∀ (l : V × Fin b) (F : Fin b → Fin b → ℝ≥0∞), N ^ 2 * ∑ p, ∑ i, ∑ q, ∑ j, (Q : ℝ≥0∞) ^ 4 * (cr K (dl l + dl (u, p)) * cr K (dl l + dl (u, q)) * F i j)
      = GG K Q u l.1 ^ 2 * ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 4 * F i j := fun l F => by
    have r := ro l.1 l.2
    calc _ = N ^ 2 * ((∑ p, cr K (dl l + dl (u, p))) * (∑ q, cr K (dl l + dl (u, q))) * ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 4 * F i j) := by
          congr 1
          rw [mul_assoc, sum_mul]
          refine sum_congr rfl fun p _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_mul, mul_sum]
          refine sum_congr rfl fun q _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = (N * ∑ p, cr K (dl l + dl (u, p))) ^ 2 * ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 4 * F i j := by ring
      _ = _ := by rw [r]
  have third : N ^ 2 * ∑ p, ∑ i, ∑ q, ∑ j, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (x, i) + dl (y, j)) * cr K (dl (y, j) + dl (u, p)) * cr K (dl (y, j) + dl (u, q)))
      = Q ^ 2 * (GG K Q x y * GG K Q u y ^ 2) := by
    calc _ = ∑ j, N ^ 2 * ∑ p, ∑ i, ∑ q, ∑ j' : Fin b, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (y, j) + dl (u, p)) * cr K (dl (y, j) + dl (u, q)) * if j' = j then cr K (dl (x, i) + dl (y, j)) else 0) := by
          rw [← mul_sum, ← sum_out]
          congr 1
          refine sum_congr rfl fun p _ => sum_congr rfl fun i _ => sum_congr rfl fun q _ => sum_congr rfl fun j _ => ?_
          simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
          ring
      _ = ∑ j, GG K Q u y ^ 2 * ∑ i, (Q : ℝ≥0∞) ^ 4 * cr K (dl (x, i) + dl (y, j)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [two' (y, j) fun i j' => if j' = j then cr K (dl (x, i) + dl (y, j)) else 0]
          simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      _ = _ := by
          unfold GG
          rw [sum_comm (s := univ) (t := univ) (f := fun i j => (Q : ℝ≥0∞) ^ 2 * cr K (dl (x, i) + dl (y, j)))]
          simp only [mul_sum, sum_mul]
          exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have second : N ^ 2 * ∑ p, ∑ i, ∑ q, ∑ j, (Q : ℝ≥0∞) ^ 4 * ∑ l, ∑ k, K s(k, l) * (cr K (dl l + dl (u, p)) * cr K (dl l + dl (u, q)) * av K l (x, i) k (y, j))
      ≤ θ * ∑ l, GG K Q u l ^ 2 * SB K Q l x l y + Q ^ 2 * ∑ l, ∑ k, J k l * (GG K Q u l ^ 2 * (GG K Q l x * GG K Q k y)) := by
    calc _ = ∑ l : V × Fin b, ∑ k : V × Fin b, K s(k, l) * (GG K Q u l.1 ^ 2 * ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 4 * av K l (x, i) k (y, j)) := by
          simp only [← two']
          simp only [mul_sum]
          rw [sum_out]
          refine sum_congr rfl fun l _ => ?_
          rw [sum_out]
          exact sum_congr rfl fun k _ => sum_congr rfl fun p _ => sum_congr rfl fun i _ => sum_congr rfl fun q _ => sum_congr rfl fun j _ => by ring
      _ ≤ ∑ l : V × Fin b, ∑ k : V × Fin b, ((if k.1 = l.1 then (θ : ℝ≥0∞) else 0) + J k.1 l.1 * Q ^ 2) * (GG K Q u l.1 ^ 2 * ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 4 * av K l (x, i) k (y, j)) := by
          gcongr with l _ k _
          have := ENNReal.coe_le_coe.2 (hJ k l)
          push_cast [apply_ite ((↑) : ℝ≥0 → ℝ≥0∞)] at this
          exact this
      _ = ∑ l : V, ∑ k : V, ((if k = l then (θ : ℝ≥0∞) else 0) + J k l * Q ^ 2) * (GG K Q u l ^ 2 * SB K Q l x k y) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun l _ => ?_
          simp only [Fintype.sum_prod_type]
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          have c : ∑ n, ∑ m, ∑ i, ∑ j, (Q : ℝ≥0∞) ^ 4 * av K (l, n) (x, i) (k, m) (y, j) = SB K Q l x k y := sum_congr rfl fun n _ => sum_comm
          rw [← c]
          simp only [mul_sum]
      _ = θ * ∑ l, GG K Q u l ^ 2 * SB K Q l x l y + Q ^ 2 * ∑ l, ∑ k, J k l * (GG K Q u l ^ 2 * SB K Q l x k y) := by
          simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_sum]
          congr 1
          exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
      _ ≤ _ := by gcongr; exact SB_le K Q _ _ _ _
  calc _ ≤ N ^ 2 * ∑ p, ∑ i, ∑ q, ∑ j, (Q : ℝ≥0∞) ^ 4 * (av K (u, p) (x, i) (u, q) (y, j)
        + ∑ l, ∑ k, K s(k, l) * (cr K (dl l + dl (u, p)) * cr K (dl l + dl (u, q)) * av K l (x, i) k (y, j))
        + cr K (dl (x, i) + dl (y, j)) * cr K (dl (y, j) + dl (u, p)) * cr K (dl (y, j) + dl (u, q))) := by
        rw [q1]; gcongr; exact growth_cr K _ _ _ _
    _ = N ^ 2 * SB K Q u x u y
        + N ^ 2 * ∑ p, ∑ i, ∑ q, ∑ j, (Q : ℝ≥0∞) ^ 4 * ∑ l, ∑ k, K s(k, l) * (cr K (dl l + dl (u, p)) * cr K (dl l + dl (u, q)) * av K l (x, i) k (y, j))
        + N ^ 2 * ∑ p, ∑ i, ∑ q, ∑ j, (Q : ℝ≥0∞) ^ 4 * (cr K (dl (x, i) + dl (y, j)) * cr K (dl (y, j) + dl (u, p)) * cr K (dl (y, j) + dl (u, q))) := by
        unfold SB; simp only [mul_add, sum_add_distrib]
    _ ≤ N ^ 2 * SB K Q u x u y + (θ * ∑ l, GG K Q u l ^ 2 * SB K Q l x l y + Q ^ 2 * ∑ l, ∑ k, J k l * (GG K Q u l ^ 2 * (GG K Q l x * GG K Q k y)))
        + Q ^ 2 * (GG K Q x y * GG K Q u y ^ 2) := by rw [third]; gcongr
    _ = _ := by ring

end DSTriviality.Current

/-! ### Limit of large blocks -/

namespace DSTriviality.GS

open Current
open Spin (Law ising ising_law Tm G G4)
open PhiFour (nsq pair avg weight site)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `½ ⟨φ_x φ_y; φ_u²⟩`. -/
noncomputable def TT (ρ : Measure ℝ) (J : Matrix V V ℝ) (u x y : V) : ℝ := (G4 ρ J u x u y - G ρ J x y * G ρ J u u) / 2

lemma exch_KB {θ Q : ℝ≥0} {J : V → V → ℝ≥0} {sJ : ∀ x y, J x y = J y x} {b : ℕ} : Exch (KB θ Q J sJ b) := fun π x i y j => by
  rw [KB_mk, KB_mk]
  have : (x = y ∧ π x i = π y j) ↔ (x = y ∧ i = j) := and_congr_right fun h => by subst h; exact (π x).injective.eq_iff
  simp only [this]

/-- The inequality for the block law. -/
theorem growth_blk (θ Q : ℝ≥0) (b : ℕ) (J : V → V → ℝ≥0) (sJ : ∀ x y, J x y = J y x) (x y u : V) :
    let g := G (blk θ Q b) fun u v => (J u v : ℝ)
    let T := TT (blk θ Q b) fun u v => (J u v : ℝ)
    ((b : ℝ) * Q ^ 2) ^ 2 * (g u x * g u y) ≤ ((b : ℝ) * Q ^ 2) ^ 2 * T u x y + θ * ∑ l, g u l ^ 2 * T l x y
      + Q ^ 2 * (∑ l, ∑ k, J k l * (g u l ^ 2 * (g l x * g k y)) + g x y * g u y ^ 2) := by
  intro g T
  set K := KB θ Q J sJ b with hK
  have E : ∀ {f : (V → ℝ) → ℝ}, Measurable f → Spin.ev (ising 1) (KM K) (fun φ => f fun x => Q * ∑ i, φ (x, i)) = Spin.ev (blk θ Q b) (fun u v => (J u v : ℝ)) f :=
    fun hf => ev_block (θ := θ) (Q := Q) (J := J) (sJ := sJ) (b := b) hf
  have g0 : ∀ x y, 0 ≤ g x y := fun x y => by
    change 0 ≤ G (blk θ Q b) (fun u v => (J u v : ℝ)) x y
    rw [G_blk sJ]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (by positivity) (Spin.G_nonneg (ising_law 1) (fun _ _ => NNReal.coe_nonneg _) _ _)
  have eg : ∀ x y, GG K Q x y = ENNReal.ofReal (g x y) := fun x y => by
    rw [GG_ev _ (fun p => KB_diag p)]; exact congrArg ENNReal.ofReal (E (f := fun φ => φ x * φ y) (by fun_prop))
  have e4 : ∀ u, F4 K Q u x u y = ENNReal.ofReal (G4 (blk θ Q b) (fun u v => (J u v : ℝ)) u x u y) := fun u => by
    rw [F4_ev _ (fun p => KB_diag p)]; exact congrArg ENNReal.ofReal (E (f := fun φ => φ u * φ x * (φ u * φ y)) (by fun_prop))
  have g40 : ∀ u, 0 ≤ G4 (blk θ Q b) (fun u v => (J u v : ℝ)) u x u y := fun u => by
    have := E (f := fun φ => φ u * φ x * (φ u * φ y)) (by fun_prop)
    unfold G4
    rw [← this]
    have L := ising_law 1
    have e : ∀ φ : V × Fin b → ℝ, (Q * ∑ i, φ (u, i)) * (Q * ∑ i, φ (x, i)) * ((Q * ∑ i, φ (u, i)) * (Q * ∑ i, φ (y, i)))
        = ∑ i, ∑ j, ∑ k, ∑ l, (Q : ℝ) ^ 4 * (φ (u, i) * φ (x, j) * (φ (u, k) * φ (y, l))) := fun φ => by
      rw [show ∀ q A B C D : ℝ, q * A * (q * B) * (q * C * (q * D)) = q ^ 4 * ((A * B) * (C * D)) from fun q A B C D => by ring, sum_mul_sum, sum_mul_sum]
      simp only [sum_mul]
      simp only [mul_sum]
    have tm : ∀ i j k l, Tm (nsq (ι := V × Fin b)) fun φ => (Q : ℝ) ^ 4 * (φ (u, i) * φ (x, j) * (φ (u, k) * φ (y, l))) := fun i j k l => (Tm.const _).mul (Spin.tm4 _ _ _ _)
    have N := PhiFour.nsq_nonneg (ι := V × Fin b)
    simp only [e]
    rw [Spin.ev_sum L _ _ fun i => Tm.sum N _ fun j => Tm.sum N _ fun k => Tm.sum N _ fun l => tm i j k l]
    simp only [Spin.ev_sum L _ _ fun j => Tm.sum N _ fun k => Tm.sum N _ fun l => tm _ j k l, Spin.ev_sum L _ _ fun k => Tm.sum N _ fun l => tm _ _ k l,
      Spin.ev_sum L _ _ fun l => tm _ _ _ l, Spin.ev_mul]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ => mul_nonneg (by positivity) (Spin.G4_nonneg L (KM_nonneg K) _ _ _ _)
  have ft : ∀ l k, SB K Q l x k y ≠ ∞ := fun l k => ne_top_of_le_ne_top (ENNReal.mul_ne_top (GG_top K Q _ _) (GG_top K Q _ _)) (SB_le K Q _ _ _ _)
  have eT : ∀ u, (SB K Q u x u y).toReal = T u x y := fun u => by
    have d := congrArg ENNReal.toReal (SB_diag K Q u x y)
    rw [e4, eg, eg, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ft u u)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (g40 u), ENNReal.toReal_ofReal (g0 _ _), ENNReal.toReal_ofReal (g0 _ _), ENNReal.toReal_ofNat] at d
    change _ = (G4 _ _ u x u y - g x y * g u u) / 2
    linarith
  have T0 : ∀ u, 0 ≤ T u x y := fun u => by rw [← eT]; exact ENNReal.toReal_nonneg
  have eS : ∀ u, SB K Q u x u y = ENNReal.ofReal (T u x y) := fun u => by rw [← eT, ENNReal.ofReal_toReal (ft u u)]
  have m := growth_GG Q (exch_KB (θ := θ) (Q := Q) (sJ := sJ) (b := b)) (θ := θ) (J := J) (fun p q => by
    rw [KB_mk]; split_ifs with h1 h2 <;> simp_all) x y u
  rw [← hK] at m
  simp only [eg, eS] at m
  have c : ∀ a : ℝ≥0, (a : ℝ≥0∞) = ENNReal.ofReal a := fun a => ENNReal.ofReal_coe_nnreal.symm
  have cb : (b : ℝ≥0∞) = ENNReal.ofReal b := (ENNReal.ofReal_natCast b).symm
  have s1 : ∀ l, ENNReal.ofReal (g u l) ^ 2 * ENNReal.ofReal (T l x y) = ENNReal.ofReal (g u l ^ 2 * T l x y) := fun l => by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (g0 _ _)]
  have s2 : ∀ l k, (J k l : ℝ≥0∞) * (ENNReal.ofReal (g u l) ^ 2 * (ENNReal.ofReal (g l x) * ENNReal.ofReal (g k y))) = ENNReal.ofReal (J k l * (g u l ^ 2 * (g l x * g k y))) := fun l k => by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (g0 _ _), ENNReal.ofReal_mul (g0 _ _), c]
  have p1 : ∀ l, 0 ≤ g u l ^ 2 * T l x y := fun l => mul_nonneg (sq_nonneg _) (T0 l)
  have p2 : ∀ l k, 0 ≤ (J k l : ℝ) * (g u l ^ 2 * (g l x * g k y)) := fun l k => mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (g0 _ _) (g0 _ _)))
  have p3 : 0 ≤ g x y * g u y ^ 2 := mul_nonneg (g0 _ _) (sq_nonneg _)
  have s3 : ENNReal.ofReal (g x y) * ENNReal.ofReal (g u y) ^ 2 = ENNReal.ofReal (g x y * g u y ^ 2) := by rw [ENNReal.ofReal_mul (g0 _ _), ENNReal.ofReal_pow (g0 _ _)]
  have s4 : (b * Q ^ 2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal (((b : ℝ) * Q ^ 2) ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ← c, ← cb]
  have s5 : (Q : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((Q : ℝ) ^ 2) := by rw [ENNReal.ofReal_pow (by positivity), ← c]
  have pp := fun l => sum_nonneg fun k (_ : k ∈ univ) => p2 l k
  have P2 := sum_nonneg fun l (_ : l ∈ univ) => pp l
  have P1 := sum_nonneg fun l (_ : l ∈ univ) => p1 l
  simp only [s1, s2] at m
  rw [sum_congr rfl fun l _ => (ENNReal.ofReal_sum_of_nonneg fun k _ => p2 l k).symm, ← ENNReal.ofReal_sum_of_nonneg fun l _ => pp l, ← ENNReal.ofReal_sum_of_nonneg fun l _ => p1 l,
    s3, s4, s5, c θ, ← ENNReal.ofReal_mul (g0 _ _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add P2 p3, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (T0 u)) (mul_nonneg (by positivity) P1),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by positivity) (T0 u)) (mul_nonneg (by positivity) P1)) (mul_nonneg (by positivity) (add_nonneg P2 p3)),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (mul_nonneg (by positivity) (T0 u)) (mul_nonneg (by positivity) P1)) (mul_nonneg (by positivity) (add_nonneg P2 p3)))] at m
  exact m

/-- **The inequality for one coefficient of `φ⁴`.** -/
theorem growth_hom {l : ℝ} (hl : 0 < l) (mu : ℝ) (J : V → V → ℝ≥0) (sJ : ∀ x y, J x y = J y x) (x y u : V) :
    let g := G (nphi l mu) fun u v => (J u v : ℝ)
    let T := TT (nphi l mu) fun u v => (J u v : ℝ)
    g u x * g u y ≤ T u x y + 12 * l * ∑ k, g u k ^ 2 * T k x y := by
  intro g T
  set ν := mu * al l ^ 2 with hν
  have a0 := al_pos hl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (den_pos ν)
  have lg : ∀ a b, Tendsto (fun k => G (bl l mu k) (fun u v => (J u v : ℝ)) a b) atTop (𝓝 (g a b)) := fun a b => ev_lim hl _ (by fun_prop) ((Spin.tm_coord _).mul (Spin.tm_coord _))
  have lT : ∀ a, Tendsto (fun k => TT (bl l mu k) (fun u v => (J u v : ℝ)) a x y) atTop (𝓝 (T a x y)) := fun a =>
    (((ev_lim hl _ (f := fun φ => φ a * φ x * (φ a * φ y)) (by fun_prop) (Spin.tm4 _ _ _ _)).sub ((lg x y).mul (lg a a))).div_const 2)
  -- the two coefficients
  have c1 : Tendsto (fun k => 1 / (al l ^ 4 * (1 + ν / be k ^ 2))) atTop (𝓝 (12 * l)) := by
    have : Tendsto (fun k => 1 / (al l ^ 4 * (1 + ν / be k ^ 2))) atTop (𝓝 (1 / (al l ^ 4 * (1 + 0)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp be_top)))) (by positivity)
    convert this using 2
    have := al_four hl
    field_simp
    linarith
  have c2 : Tendsto (fun k => 1 / (al l ^ 2 * be k ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop two_ne_zero).comp be_top).const_mul_atTop (by positivity))
  have rhs := ((lT u).add (c1.mul (tendsto_finsetSum univ fun k _ => ((lg u k).pow 2).mul (lT k)))).add
    (c2.mul ((tendsto_finsetSum univ fun m _ => tendsto_finsetSum univ fun k _ => ((((lg u m).pow 2).mul ((lg m x).mul (lg k y))).const_mul (J k m : ℝ))).add ((lg x y).mul ((lg u y).pow 2))))
  rw [zero_mul, add_zero] at rhs
  refine le_of_tendsto_of_tendsto ((lg u x).mul (lg u y)) rhs ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  obtain ⟨b0, hp⟩ := hN k hk
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = th ν k := ⟨⟨th ν k, one_div_nonneg.2 hp.le⟩, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, (Q : ℝ) = al l / be k ^ 3 := ⟨⟨al l / be k ^ 3, div_nonneg a0.le (pow_pos b0 _).le⟩, rfl⟩
  have m := growth_blk θ Q k J sJ x y u
  dsimp only at m
  rw [hθ, hQ] at m
  change _ * (G (bl l mu k) _ u x * G (bl l mu k) _ u y) ≤ _ * TT (bl l mu k) _ u x y + th ν k * ∑ m, G (bl l mu k) _ u m ^ 2 * TT (bl l mu k) _ m x y
    + _ * (∑ m, ∑ n, _ * (G (bl l mu k) _ u m ^ 2 * (G (bl l mu k) _ m x * G (bl l mu k) _ n y)) + G (bl l mu k) _ x y * G (bl l mu k) _ u y ^ 2) at m
  set A := G (bl l mu k) (fun u v => (J u v : ℝ)) u x * G (bl l mu k) (fun u v => (J u v : ℝ)) u y
  set B := TT (bl l mu k) (fun u v => (J u v : ℝ)) u x y
  set C := ∑ m, G (bl l mu k) (fun u v => (J u v : ℝ)) u m ^ 2 * TT (bl l mu k) (fun u v => (J u v : ℝ)) m x y
  set D := ∑ m, ∑ n, (J n m : ℝ) * (G (bl l mu k) (fun u v => (J u v : ℝ)) u m ^ 2 * (G (bl l mu k) (fun u v => (J u v : ℝ)) m x * G (bl l mu k) (fun u v => (J u v : ℝ)) n y))
    + G (bl l mu k) (fun u v => (J u v : ℝ)) x y * G (bl l mu k) (fun u v => (J u v : ℝ)) u y ^ 2
  have q : 0 < 1 + ν / be k ^ 2 := by
    have : 1 + ν / be k ^ 2 = (be k ^ 4 + ν * be k ^ 2) / be k ^ 4 := by field_simp
    rw [this]; positivity
  have n1 : ((k : ℝ) * (al l / be k ^ 3) ^ 2) ^ 2 = al l ^ 4 / be k ^ 4 := by rw [← be_four k]; field_simp
  have n2 : th ν k = al l ^ 4 / be k ^ 4 * (1 / (al l ^ 4 * (1 + ν / be k ^ 2))) := by
    unfold th
    have : be k ^ 4 + ν * be k ^ 2 = be k ^ 4 * (1 + ν / be k ^ 2) := by field_simp
    rw [this]; field_simp
  have n3 : (al l / be k ^ 3) ^ 2 = al l ^ 4 / be k ^ 4 * (1 / (al l ^ 2 * be k ^ 2)) := by field_simp
  rw [n1, n2, n3] at m
  have pos : 0 < al l ^ 4 / be k ^ 4 := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  calc _ ≤ _ := m
    _ = _ := by ring

end DSTriviality.GS

/-! ### Coefficients and masses that depend on the site -/

namespace FlatTriviality

open DSTriviality DSTriviality.GS
open DSTriviality.Spin (G G4)

variable {V : Type} [Fintype V] [DecidableEq V]

lemma scale_int (c : V → ℝ) (hc : ∀ x, 0 < c x) (F : (V → ℝ) → ℝ) : ∫ φ, F φ = (∏ x, c x) * ∫ ψ : V → ℝ, F fun x => c x * ψ x := by
  have pc : 0 < ∏ x, c x := prod_pos fun x _ => hc x
  have hd : Matrix.det (Matrix.diagonal c) ≠ 0 := by rw [Matrix.det_diagonal]; exact pc.ne'
  have e : ∀ ψ : V → ℝ, (Matrix.diagonal c).mulVecLin ψ = fun x => c x * ψ x := fun ψ => by
    ext x; rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  have me : MeasurableEmbedding fun ψ : V → ℝ => fun x => c x * ψ x :=
    (Homeomorph.piCongrRight fun x => Homeomorph.mulLeft₀ (c x) (hc x).ne').measurableEmbedding
  conv_lhs => rw [← Real.smul_map_diagonal_volume_pi hd]
  rw [integral_smul_measure, Matrix.det_diagonal, abs_of_pos pc, ENNReal.toReal_ofReal pc.le, smul_eq_mul,
    show ((Matrix.diagonal c).mulVecLin : (V → ℝ) → V → ℝ) = fun ψ x => c x * ψ x from funext e, me.integral_map]

/-- **`prop:growth`.** -/
theorem growth : Growth := by
  intro V _ _ lam mu J hl hJ sJ x y u
  set c : V → ℝ := fun x => 1 / √√(lam x) with hc
  have r : ∀ x, 0 < √√(lam x) := fun x => Real.sqrt_pos.2 (Real.sqrt_pos.2 (hl x))
  have c0 : ∀ x, 0 < c x := fun x => one_div_pos.2 (r x)
  have r4 : ∀ x, √√(lam x) ^ 4 = lam x := fun x => by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hl x).le]
  have c4 : ∀ x, lam x * c x ^ 4 = 1 := fun x => by rw [hc]; dsimp only; rw [div_pow, r4, one_pow]; field_simp [(hl x).ne']
  set m := ∑ x, |mu x * c x ^ 2| with hm
  have m0 : ∀ x, 0 ≤ m - mu x * c x ^ 2 := fun x => sub_nonneg.2 ((le_abs_self _).trans (single_le_sum (f := fun x => |mu x * c x ^ 2|) (fun _ _ => abs_nonneg _) (mem_univ x)))
  set J' : V → V → ℝ≥0 := fun x y => ⟨J x y * c x * c y + if x = y then m - mu x * c x ^ 2 else 0,
    add_nonneg (mul_nonneg (mul_nonneg (hJ x y) (c0 x).le) (c0 y).le) (by split_ifs; exacts [m0 x, le_rfl])⟩ with hJ'
  have sJ' : ∀ x y, J' x y = J' y x := fun x y => by
    apply NNReal.eq
    change J x y * c x * c y + _ = J y x * c y * c x + _
    rw [sJ x y]
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
  set M : Matrix V V ℝ := fun x y => (J' x y : ℝ) with hM
  have wq : ∀ ψ : V → ℝ, PhiFour.weight (fun _ => 4 * 1) (fun _ => m) M ψ = wt lam mu J fun x => c x * ψ x := fun ψ => by
    unfold PhiFour.weight wt PhiFour.site PhiFour.pair
    congr 1
    have e : ∀ x y, (J' x y : ℝ) * ψ x * ψ y = J x y * (c x * ψ x) * (c y * ψ y) + if x = y then (m - mu x * c x ^ 2) * ψ x ^ 2 else 0 := fun x y => by
      change (J x y * c x * c y + if x = y then m - mu x * c x ^ 2 else 0) * ψ x * ψ y = _
      by_cases h : x = y
      · subst h; simp only [ite_true]; ring
      · simp only [h, ite_false]; ring
    have e2 : ∑ x, ∑ y, (J' x y : ℝ) * ψ x * ψ y = ∑ x, ∑ y, J x y * (c x * ψ x) * (c y * ψ y) + ∑ x, (m - mu x * c x ^ 2) * ψ x ^ 2 := by
      simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    rw [e2, mul_add, ← add_assoc, add_right_comm]
    congr 1
    rw [mul_sum, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    linear_combination ψ x ^ 4 * c4 x
  have mq : ∀ f : (V → ℝ) → ℝ, mean lam mu J f = Spin.ev (nphi 1 m) M fun ψ => f fun x => c x * ψ x := fun f => by
    have pc : 0 < ∏ x, c x := prod_pos fun x _ => c0 x
    rw [ev_avg one_pos]
    unfold mean PhiFour.avg
    rw [scale_int c c0, scale_int c c0 (wt lam mu J), mul_div_mul_left _ _ pc.ne']
    simp only [wq]
  have h := growth_hom one_pos m J' sJ' x y u
  change G (nphi 1 m) M u x * G (nphi 1 m) M u y ≤ TT (nphi 1 m) M u x y + 12 * 1 * ∑ k, G (nphi 1 m) M u k ^ 2 * TT (nphi 1 m) M k x y at h
  set g := G (nphi 1 m) M
  have eg : ∀ x y, two lam mu J x y = c x * c y * g x y := fun x y => by
    unfold two
    rw [mq, show (fun ψ : V → ℝ => c x * ψ x * (c y * ψ y)) = fun ψ => c x * c y * (ψ x * ψ y) from funext fun ψ => by ring, Spin.ev_mul]
    rfl
  have eT : ∀ u, resp lam mu J u x y = c x * c y * c u ^ 2 * TT (nphi 1 m) M u x y := fun u => by
    unfold resp TT
    rw [eg, eg, mq, show (fun ψ : V → ℝ => c x * ψ x * (c y * ψ y) * (c u * ψ u) ^ 2) = fun ψ => c x * c y * c u ^ 2 * (ψ u * ψ x * (ψ u * ψ y)) from funext fun ψ => by ring, Spin.ev_mul]
    change (_ * G4 (nphi 1 m) M u x u y - _) / 2 = _ * ((G4 (nphi 1 m) M u x u y - g x y * g u u) / 2)
    ring
  have gs : ∀ x y, g x y = g y x := fun x y => by
    change Spin.ev (nphi 1 m) M (fun φ => φ x * φ y) = Spin.ev (nphi 1 m) M fun φ => φ y * φ x
    simp only [mul_comm]
  have sm : ∑ k, lam k * two lam mu J k u ^ 2 * resp lam mu J k x y = c x * c y * c u ^ 2 * ∑ k, g u k ^ 2 * TT (nphi 1 m) M k x y := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [eg, eT, gs k u]
    linear_combination (c x * c y * c u ^ 2 * (g u k ^ 2 * TT (nphi 1 m) M k x y)) * c4 k
  rw [eg, eg, eT, sm, gs x u]
  have p : 0 ≤ c x * c y * c u ^ 2 := by have := c0 x; have := c0 y; positivity
  calc _ = c x * c y * c u ^ 2 * (g u x * g u y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h p
    _ = _ := by ring

end FlatTriviality
