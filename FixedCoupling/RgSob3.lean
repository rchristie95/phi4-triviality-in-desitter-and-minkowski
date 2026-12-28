import FixedCoupling.RgSob2

/-!
`notes/t2_t4_norms.md`, Lemma 6 (change of scale of the regulators), on the torus `(ℤ/L^N)^d`.

* `sob_lemma6a` is the first claim of (a), for a block `b ⊂ B` with corners `a`, `A`. The factor is `(ℓ₊/ℓ) L⁻²`, which is
  `L⁻³` for `ℓ₊ = ℓ/L`. `b` and `B` need not belong to a partition. `B^(□,1)` must not wind around the torus. The note
  assumes `j + 1 < N`, which gives this for `L ≥ 33` only; here it is a hypothesis.
* `sob_Blk d L N j` indexes the blocks of scale `j` of the torus of side `L^N`; `sob_co` is the corner, `sob_blk`,
  `sob_nbd`, `sob_cht` the sites, the neighbourhood of `k` layers and its chart. `sob_sub B` is the set of the `L^d` blocks
  of scale `j` in `B`, and `sob_clos X` the closure.
* `sob_lemma6a_reg`: `G~_j(X)^q ≤ G~_+(closure of X)` for `d = 4` if `L² ≥ C q`.
* `sob_lemma6b`: `log H_j(X) = L² (g/g₊)^(1/2) log H_+(X)`, and `H_j^(1/q) ≤ H_+^r` if `L² ≥ √2 q r`.
* `sob_lemma6_cG`: `𝒢_j^(q)(X) ≤ 𝒢_+^(1/r)(X)` for unions `X` of blocks of the next scale, if `L² ≥ C q r`.

The remark of the lemma about `G` is in `RgSob8`. The remark that for other `X` the decaying part of `𝒢_j` gives no decay on
the closure is not formalised.
-/

open scoped NNReal ENNReal
open Finset

namespace Rg

variable {d M : ℕ}

/-! ### Summation along paths -/

/-- The `ℓ¹` distance on `ℤ^d`. -/
def sob_rho (a x : Fin d → ℤ) : ℕ := ∑ i, (x i - a i).natAbs

theorem sob_rho_st (a x : Fin d → ℤ) (i : Fin d) (s : Bool) : sob_rho a (x + sob_st (i, s)) ≤ sob_rho a x + 1 := by
  rw [sob_rho, sob_rho, ← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  have h1 : ∀ j ∈ univ.erase i, ((x + sob_st (i, s)) j - a j).natAbs = (x j - a j).natAbs := fun j hj => by
    simp [sob_st, (Finset.mem_erase.1 hj).1]
  rw [Finset.sum_congr rfl h1]
  have h2 : ((x + sob_st (i, s)) i - a i).natAbs ≤ (x i - a i).natAbs + 1 := by
    simp only [sob_st, Pi.add_apply, Pi.single_eq_same]; cases s <;> simp <;> omega
  omega

/-- If the differences are at most `β(|x - a|)`, then `|g(x) - g(a)| ≤ |x - a| β(|x - a|)`. -/
theorem sob_path (g : (Fin d → ℤ) → ℝ) (a : Fin d → ℤ) (β : ℕ → ℝ) (hβ : Monotone β)
    (h : ∀ x e, |sob_d e g x| ≤ β (sob_rho a x)) :
    ∀ m x, sob_rho a x = m → |g x - g a| ≤ m * β m := by
  intro m
  induction m with
  | zero =>
    intro x hx
    have : x = a := by
      funext i
      have := (Finset.sum_eq_zero_iff.1 hx) i (mem_univ i)
      omega
    subst this; simp
  | succ m ih =>
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ a i := by
      by_contra hc
      push Not at hc
      rw [sob_rho, Finset.sum_eq_zero fun i _ => by rw [hc i]; simp] at hx
      omega
    obtain ⟨s, hs⟩ : ∃ s : Bool, ((x + sob_st (i, s)) i - a i).natAbs + 1 = (x i - a i).natAbs := by
      rcases lt_or_gt_of_ne hi with h1 | h1
      · exact ⟨true, by simp [sob_st]; omega⟩
      · exact ⟨false, by simp [sob_st]; omega⟩
    have h2 : sob_rho a (x + sob_st (i, s)) = m := by
      rw [sob_rho, ← Finset.add_sum_erase _ _ (mem_univ i)] at hx ⊢
      have h1 : ∀ j ∈ univ.erase i, ((x + sob_st (i, s)) j - a j).natAbs = (x j - a j).natAbs := fun j hj => by
        simp [sob_st, (Finset.mem_erase.1 hj).1]
      rw [Finset.sum_congr rfl h1]
      omega
    have h3 := ih _ h2
    have h4 := h x (i, s)
    rw [hx, sob_d] at h4
    have h5 : β m ≤ β (m + 1) := hβ (Nat.le_succ m)
    have h6 : (m : ℝ) * β m ≤ m * β (m + 1) := by gcongr
    calc |g x - g a| = |(g (x + sob_st (i, s)) - g a) - (g (x + sob_st (i, s)) - g x)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ m * β m + β (m + 1) := add_le_add h3 h4
      _ ≤ _ := by push_cast; linarith

theorem sob_d_sub (e : Fin d × Bool) (f g : (Fin d → ℤ) → ℝ) :
    sob_d e (fun x => f x - g x) = fun x => sob_d e f x - sob_d e g x := by
  funext x; simp only [sob_d]; ring

/-- **Lemma 6 (a)**, first claim. `a`, `A` are the corners of `b ⊂ B`. -/
theorem sob_lemma6a (d P k : ℕ) (hP : 2 ≤ P) : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (R L : ℕ), 0 < R → 0 < L →
    (2 * k + 2) * R ≤ M → (2 * k + 1) * (L * R) ≤ M →
    ∀ (a A : Fin d → ℤ), (∀ i, A i ≤ a i ∧ a i + R ≤ A i + (L * R : ℕ)) →
    ∀ (l lp : ℝ≥0), l ≠ 0 → lp ≠ 0 → ∀ φ : norm_Site d M → ℝ,
      norm_PhiA l R P (sob_nb M a R k) (sob_ch (sob_sh a R k)) φ
        ≤ C * ((lp : ℝ) / l * ((L : ℝ) ^ 2)⁻¹)
          * norm_PhiA lp (L * R : ℕ) P (sob_nb M A (L * R) k) (sob_ch (sob_sh A (L * R) k)) φ := by
  set c : ℝ := d * (k + 2 + 2 * P) + 1 with hc
  have hc1 : 1 ≤ c := by rw [hc]; have : (0:ℝ) ≤ d * (k + 2 + 2 * P) := by positivity
                         linarith
  have hC0 := sob_C_pos P
  refine ⟨sob_C P * c ^ 2, by positivity, ?_⟩
  intro M _ R L hR hL hM hM' a A haA l lp hl hlp φ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hl' : (0 : ℝ) < l := by positivity
  have hlp' : (0 : ℝ) < lp := by positivity
  set Y := sob_nb M a R k with hY
  set Yp := sob_nb M A (L * R) k with hYp
  have hinc : ∀ n : Fin d → ℤ, (∀ i, sob_sh a R k i ≤ n i ∧ n i < sob_sh a R k i + ((2 * k + 1) * R : ℕ)) →
      ∀ i, sob_sh A (L * R) k i ≤ n i ∧ n i < sob_sh A (L * R) k i + ((2 * k + 1) * (L * R) : ℕ) := by
    intro n hn i
    have h1 := hn i; have h2 := haA i
    simp only [sob_sh] at h1 ⊢
    have h3 : (k : ℤ) * R ≤ k * (L * R) := by
      have : (1 : ℤ) ≤ L := by exact_mod_cast hL
      have h4 : (0 : ℤ) ≤ k * R := by positivity
      nlinarith
    push_cast at h1 h2 ⊢
    constructor <;> nlinarith
  have key : ∀ s, norm_PhiA lp (L * R : ℕ) P Yp (sob_ch (sob_sh A (L * R) k)) φ < s →
      norm_PhiA l R P Y (sob_ch (sob_sh a R k)) φ
        ≤ sob_C P * c ^ 2 * ((lp : ℝ) / l * ((L : ℝ) ^ 2)⁻¹) * s := by
    intro s hs
    have hs0 : 0 ≤ s := (apply_nonneg _ _).trans hs.le
    obtain ⟨w, ⟨α, β, hw⟩, hws⟩ := norm_inf_lt _ _ _ hs
    set f : (Fin d → ℤ) → ℝ := fun n => (φ + w) (sob_pi M n) with hf
    have hfb := (sob_Phi_iff hlp (φ + w) hs0).1 hws.le
    set K : ℝ := s * lp / ((L : ℝ) * R) ^ 2 with hK
    have hK0 : 0 ≤ K := by positivity
    -- differences of order at least 2
    have hf2 : ∀ (e e' : Fin d × Bool) (v : List (Fin d × Bool)), (e :: e' :: v).length ≤ P → ∀ x,
        |sob_D (e :: e' :: v) f x| ≤ K * R ^ 2 * ((R : ℝ) ^ (e :: e' :: v).length)⁻¹ := by
      intro e e' v hv x
      have h1 := hfb _ hv x
      have h2 : (0 : ℝ) < (((L * R : ℕ) : ℝ≥0) : ℝ) ^ (e :: e' :: v).length := by
        have : 0 < L * R := by positivity
        positivity
      rw [← le_div_iff₀' h2] at h1
      refine h1.trans ?_
      have h3 : K * R ^ 2 * ((R : ℝ) ^ (e :: e' :: v).length)⁻¹
          = s * lp / ((L : ℝ) ^ 2 * (R : ℝ) ^ (e :: e' :: v).length) := by
        rw [hK]; field_simp
      rw [h3]
      gcongr
      push_cast
      rw [mul_pow]
      gcongr
      simp
    -- the affine part of `f` at `a`
    set B : Fin d → ℝ := fun i => sob_d (i, true) f a with hB
    set v := sob_aff a (f a) B with hv
    set g : (Fin d → ℤ) → ℝ := fun x => f x - v x with hg
    have hga : g a = 0 := by simp [hg, hv, sob_aff]
    have hg2 : ∀ (e e' : Fin d × Bool) (l : List (Fin d × Bool)), sob_D (e :: e' :: l) g = sob_D (e :: e' :: l) f := by
      intro e e' l
      have h1 := sob_D_add (e :: e' :: l) g v
      have h2 : (fun x => g x + v x) = f := by funext x; simp [hg]
      rw [h2, hv, sob_D_aff] at h1
      rw [h1]; funext x; simp
    have hg1 : ∀ i x, |sob_d (i, true) g x| ≤ sob_rho a x * K := by
      intro i x
      have h0 : sob_d (i, true) g a = 0 := by
        rw [hg, sob_d_sub, hv, sob_d_aff]; simp [hB]
      have h1 := sob_path (sob_d (i, true) g) a (fun _ => K) monotone_const (fun y e => by
        have h2 : sob_d e (sob_d (i, true) g) y = sob_D [(i, true), e] f y := by rw [← hg2]; rfl
        rw [h2]
        refine (hf2 _ _ [] (by simpa using hP) y).trans (le_of_eq ?_)
        simp; field_simp) _ x rfl
      rwa [h0, sub_zero] at h1
    have hg1' : ∀ e x, |sob_d e g x| ≤ (sob_rho a x + 1 : ℕ) * K := by
      rintro ⟨i, s⟩ x
      cases s
      · have h1 : sob_d (i, false) g x = -sob_d (i, true) g (x + sob_st (i, false)) := by
          simp only [sob_d]
          have : x + sob_st (i, false) + sob_st (i, true) = x := by
            rw [add_assoc]; convert add_zero x using 2; simp [sob_st, ← Pi.single_add]
          rw [this]; ring
        rw [h1, abs_neg]
        refine (hg1 _ _).trans ?_
        gcongr
        exact sob_rho_st a x i false
      · refine (hg1 _ _).trans ?_
        gcongr; omega
    have hg0 : ∀ x, |g x| ≤ (sob_rho a x : ℝ) * ((sob_rho a x + 1 : ℕ) * K) := by
      intro x
      have h1 := sob_path g a (fun m => (m + 1 : ℕ) * K) (fun m m' h => by dsimp only; gcongr)
        (fun x e => hg1' e x) _ x rfl
      rwa [hga, sub_zero] at h1
    -- the extension
    set γ : ℝ := c ^ 2 * (K * R ^ 2) with hγ
    have hγ' : γ = c ^ 2 * (s * lp * ((L : ℝ) ^ 2)⁻¹) := by rw [hγ, hK]; field_simp
    obtain ⟨E, hE1, hE2⟩ := sob_ext (M := M) hR P (sob_sh a R k) ((2 * k + 1) * R) (by nlinarith) g (γ := γ)
      (by positivity) (fun u hu x hx => by
        have hr : ((sob_rho a x : ℝ) + 1) ≤ c * R := by
          have h1 : (sob_rho a x : ℝ) ≤ ∑ _i : Fin d, ((k + 2 + 2 * P) * R : ℝ) := by
            rw [sob_rho]; push_cast
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := hx i
            simp only [sob_sh] at h1
            have h2 : (2 * P : ℤ) ≤ 2 * P * R := by
              have : (1 : ℤ) ≤ R := by exact_mod_cast hR
              nlinarith [Int.natCast_nonneg P]
            have h3 : |x i - a i| ≤ (k + 2 + 2 * P) * R := by
              rw [abs_le]; push_cast at h1; constructor <;> nlinarith
            rw [Nat.cast_natAbs]; exact_mod_cast h3
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
          rw [hc]; nlinarith
        have hr0 : (0 : ℝ) ≤ sob_rho a x := by positivity
        match u with
        | [] =>
          simp only [sob_D, List.length_nil, pow_zero, inv_one, mul_one]
          refine (hg0 x).trans ?_
          push_cast
          calc (sob_rho a x : ℝ) * ((sob_rho a x + 1) * K) ≤ (c * R) * ((c * R) * K) := by
                gcongr; linarith
            _ = γ := by rw [hγ]; ring
        | [e] =>
          simp only [sob_D, List.length_singleton, pow_one]
          refine (hg1' e x).trans ?_
          push_cast
          calc ((sob_rho a x : ℝ) + 1) * K ≤ (c * R) * K := by gcongr
            _ ≤ c ^ 2 * R * K := by gcongr; nlinarith
            _ = _ := by rw [hγ]; field_simp
        | e :: e' :: u =>
          rw [hg2]
          refine (hf2 e e' u hu x).trans ?_
          rw [hγ]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc1)) (by positivity))
    have hmem : (E - φ : norm_Site d M → ℝ) ∈ norm_aff Y (sob_ch (sob_sh a R k)) := by
      refine ⟨α - f a + ∑ i, B i * a i, fun i => β i - B i, ?_⟩
      rintro x ⟨n, hn, rfl⟩
      have e1 : ∀ i, sob_ch (sob_sh a R k) (sob_pi M n) i = n i := fun i => by
        have h1 := hn i
        refine sob_ch_pi i h1.1 (h1.2.trans_le ?_)
        have : ((2 * k + 1) * R : ℕ) ≤ M := le_trans (by nlinarith) hM
        have : (((2 * k + 1) * R : ℕ) : ℤ) ≤ M := by exact_mod_cast this
        linarith
      have e2 : ∀ i, sob_ch (sob_sh A (L * R) k) (sob_pi M n) i = n i := fun i => by
        have h1 := hinc n hn i
        refine sob_ch_pi i h1.1 (h1.2.trans_le ?_)
        have : (((2 * k + 1) * (L * R) : ℕ) : ℤ) ≤ M := by exact_mod_cast hM'
        linarith
      have e3 := hw (sob_pi M n) ⟨n, hinc n hn, rfl⟩
      simp only [e2] at e3
      simp only [e1]
      rw [Pi.sub_apply, hE1 n hn]
      simp only [hg, hf, hv, sob_aff, Pi.add_apply, e3, mul_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    have h1 := norm_inf_le_add (norm_Phi l R P) _ φ hmem
    rw [add_sub_cancel] at h1
    refine h1.trans ((hE2 l hl).trans (le_of_eq ?_))
    rw [hγ']; field_simp
  set N := norm_PhiA lp (L * R : ℕ) P Yp (sob_ch (sob_sh A (L * R) k)) φ with hN
  have hcont : Filter.Tendsto (fun s : ℝ => sob_C P * c ^ 2 * ((lp : ℝ) / l * ((L : ℝ) ^ 2)⁻¹) * s)
      (nhdsWithin N (Set.Ioi N)) (nhds (sob_C P * c ^ 2 * ((lp : ℝ) / l * ((L : ℝ) ^ 2)⁻¹) * N)) := by
    have : Continuous fun s : ℝ => sob_C P * c ^ 2 * ((lp : ℝ) / l * ((L : ℝ) ^ 2)⁻¹) * s := by fun_prop
    exact (this.tendsto N).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hcont (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => key s hs)

/-! ### Blocks of the torus of side `L^N` -/

section blocks
variable {L N j : ℕ}

/-- The blocks of scale `j` (side `L^j`) of the torus of side `L^N`. -/
abbrev sob_Blk (d L N j : ℕ) := Fin d → Fin (L ^ (N - j))

/-- The corner of a block. -/
def sob_co (b : sob_Blk d L N j) : Fin d → ℤ := fun i => ((L ^ j * (b i : ℕ) : ℕ) : ℤ)

/-- The sites of a block. -/
noncomputable def sob_blk [NeZero L] (b : sob_Blk d L N j) : Finset (norm_Site d (L ^ N)) :=
  sob_bl (sob_co b) (L ^ j)

/-- The cube of the blocks at distance at most `k` from `b`: `b^□` for `k = 15`, `b^(□,1)` for `k = 16`. -/
def sob_nbd (k : ℕ) (b : sob_Blk d L N j) : Set (norm_Site d (L ^ N)) := sob_nb (L ^ N) (sob_co b) (L ^ j) k

/-- Coordinates on `sob_nbd k b`. -/
def sob_cht (k : ℕ) (b : sob_Blk d L N j) : norm_Site d (L ^ N) → Fin d → ℝ := sob_ch (sob_sh (sob_co b) (L ^ j) k)

/-- The blocks of scale `j` in a block `B` of scale `j + 1`. -/
def sob_sub (B : sob_Blk d L N (j + 1)) : Finset (sob_Blk d L N j) := univ.filter fun b => ∀ i, (b i : ℕ) / L = B i

/-- The closure of `X`: the blocks of the next scale that contain a block of `X`. -/
def sob_clos (X : Finset (sob_Blk d L N j)) : Finset (sob_Blk d L N (j + 1)) :=
  univ.filter fun B => ∃ b ∈ X, b ∈ sob_sub B

theorem sob_mem_sub {B : sob_Blk d L N (j + 1)} {b : sob_Blk d L N j} :
    b ∈ sob_sub B ↔ ∀ i, (b i : ℕ) / L = B i := by simp [sob_sub]

variable [NeZero L]

/-- A site is in the block given by its integer coordinates divided by `L^j`. -/
theorem sob_mem_blk (hj : j ≤ N) {b : sob_Blk d L N j} {x : norm_Site d (L ^ N)} :
    x ∈ sob_blk b ↔ ∀ i, (x i).val / L ^ j = b i := by
  have hR : 0 < L ^ j := pow_pos (NeZero.pos L) j
  have hM : L ^ j * L ^ (N - j) = L ^ N := by rw [← pow_add]; congr 1; omega
  rw [sob_blk, sob_mem_bl]
  constructor
  · rintro ⟨n, hn, rfl⟩ i
    have h1 := hn i
    simp only [sob_co] at h1
    have h2 : L ^ j * (b i : ℕ) + L ^ j ≤ L ^ N := by
      rw [← hM, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (b i).2
    have h2' : ((L ^ j * (b i : ℕ) : ℕ) : ℤ) + ((L ^ j : ℕ) : ℤ) ≤ ((L ^ N : ℕ) : ℤ) := by exact_mod_cast h2
    have h3 : (((sob_pi (L ^ N) n) i).val : ℤ) = n i := by
      rw [sob_pi, ZMod.val_intCast]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [← h3] at h1
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [mul_comm]; exact_mod_cast h1.1
    · rw [Nat.succ_mul, mul_comm (b i : ℕ)]; exact_mod_cast h1.2
  · intro h
    refine ⟨sob_lift x, fun i => ?_, sob_pi_lift x⟩
    simp only [sob_co, sob_lift]
    rw [← h i]
    have h1 := Nat.mul_div_le (x i).val (L ^ j)
    have h2 := Nat.lt_mul_div_succ (x i).val hR
    rw [Nat.mul_succ] at h2
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2

theorem sob_blk_disj (hj : j ≤ N) {b b' : sob_Blk d L N j} (h : b ≠ b') : Disjoint (sob_blk b) (sob_blk b') := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rw [sob_mem_blk hj] at h1 h2
  exact h (funext fun i => Fin.ext ((h1 i).symm.trans (h2 i)))

theorem sob_blk_card (hj : j ≤ N) (b : sob_Blk d L N j) : (sob_blk b).card = (L ^ j) ^ d := by
  have : NeZero (L ^ j) := inferInstance
  exact sob_bl_card (Nat.pow_le_pow_right (NeZero.pos L) hj) _

theorem sob_blk_union (hj : j + 1 ≤ N) (B : sob_Blk d L N (j + 1)) : sob_blk B = (sob_sub B).biUnion sob_blk := by
  have hR : 0 < L ^ j := pow_pos (NeZero.pos L) j
  ext x
  rw [Finset.mem_biUnion, sob_mem_blk hj]
  constructor
  · intro h
    have hlt : ∀ i, (x i).val / L ^ j < L ^ (N - j) := fun i => by
      rw [Nat.div_lt_iff_lt_mul hR, ← pow_add, show N - j + j = N by omega]
      exact ZMod.val_lt (x i)
    refine ⟨fun i => ⟨(x i).val / L ^ j, hlt i⟩, sob_mem_sub.2 fun i => ?_, (sob_mem_blk (by omega)).2 fun i => rfl⟩
    rw [← h i, Nat.div_div_eq_div_mul, pow_succ]
  · rintro ⟨b, hb, hx⟩ i
    rw [sob_mem_blk (by omega)] at hx
    rw [← sob_mem_sub.1 hb i, ← hx i, Nat.div_div_eq_div_mul, pow_succ]

theorem sob_sub_card (hj : j + 1 ≤ N) (B : sob_Blk d L N (j + 1)) : (sob_sub B).card = L ^ d := by
  have hL : 0 < L := NeZero.pos L
  have hlt : ∀ i (t : Fin L), L * (B i : ℕ) + t < L ^ (N - j) := fun i t => by
    have h1 := (B i).2
    have h2 : L ^ (N - j) = L * L ^ (N - (j + 1)) := by rw [← pow_succ']; congr 1; omega
    rw [h2]
    calc L * (B i : ℕ) + t < L * (B i : ℕ) + L := by have := t.2; omega
      _ = L * ((B i : ℕ) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have : (univ : Finset (Fin d → Fin L)).card = (sob_sub B).card := by
    refine Finset.card_nbij' (fun t i => ⟨L * (B i : ℕ) + t i, hlt i (t i)⟩) (fun b i => ⟨(b i : ℕ) % L, Nat.mod_lt _ hL⟩)
      ?_ ?_ ?_ ?_
    · intro t _
      refine sob_mem_sub.2 fun i => ?_
      simp only
      rw [Nat.mul_add_div hL, Nat.div_eq_of_lt (t i).2, add_zero]
    · intro b _; exact mem_univ _
    · intro t _
      funext i
      refine Fin.ext ?_
      simp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (t i).2]
    · intro b hb
      funext i
      refine Fin.ext ?_
      simp only
      rw [← sob_mem_sub.1 hb i]; exact Nat.div_add_mod _ _
  rw [← this]; simp

omit [NeZero L] in
theorem sob_sub_disj {B B' : sob_Blk d L N (j + 1)} (h : B ≠ B') : Disjoint (sob_sub B) (sob_sub B') := by
  rw [Finset.disjoint_left]
  intro b h1 h2
  rw [sob_mem_sub] at h1 h2
  exact h (funext fun i => Fin.ext ((h1 i).symm.trans (h2 i)))

theorem sob_co_sub {B : sob_Blk d L N (j + 1)} {b : sob_Blk d L N j} (h : b ∈ sob_sub B) (i : Fin d) :
    sob_co B i ≤ sob_co b i ∧ sob_co b i + ((L ^ j : ℕ) : ℤ) ≤ sob_co B i + (L * L ^ j : ℕ) := by
  have hL : 0 < L := NeZero.pos L
  have h1 := sob_mem_sub.1 h i
  simp only [sob_co]
  rw [← h1]
  have h2 := Nat.mul_div_le (b i : ℕ) L
  have h3 := Nat.lt_mul_div_succ (b i : ℕ) hL
  constructor
  · rw [pow_succ, mul_assoc]; exact_mod_cast Nat.mul_le_mul_left _ h2
  · have h4 : L ^ j * (b i : ℕ) + L ^ j ≤ L ^ (j + 1) * ((b i : ℕ) / L) + L * L ^ j := by
      calc L ^ j * (b i : ℕ) + L ^ j = L ^ j * ((b i : ℕ) + 1) := by ring
        _ ≤ L ^ j * (L * ((b i : ℕ) / L + 1)) := Nat.mul_le_mul_left _ h3
        _ = _ := by ring
    exact_mod_cast h4

/-! ### Lemma 6 for the regulators, in dimension 4 -/

/-- **Lemma 6 (a)**: `G~_j(X)^q ≤ G~_+(closure of X)` if `L² ≥ C q`. `b^(□,1)` is `k = 16`. -/
theorem sob_lemma6a_reg (P k : ℕ) (hP : 2 ≤ P) : ∃ C : ℝ, 0 < C ∧ ∀ (L N j : ℕ) [NeZero L], 2 ≤ L → j + 1 ≤ N →
    (2 * k + 1) * L ^ (j + 1) ≤ L ^ N → ∀ (l lp : ℝ≥0), l ≠ 0 → (lp : ℝ) = l / L → ∀ q : ℝ, 0 ≤ q → C * q ≤ (L : ℝ) ^ 2 →
    ∀ (X : Finset (sob_Blk 4 L N j)) (φ : norm_Site 4 (L ^ N) → ℝ),
      norm_Gt l (L ^ j : ℕ) P (sob_nbd k) (sob_cht k) X (fun _ => φ) ^ q
        ≤ norm_Gt lp (L ^ (j + 1) : ℕ) P (sob_nbd k) (sob_cht k) (sob_clos X) (fun _ => φ) := by
  obtain ⟨C, hC, H⟩ := sob_lemma6a 4 P k hP
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro L N j _ hL hj hW l lp hl hlp q hq hCq X φ
  have hL0 : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hl' : (0 : ℝ) < l := by positivity
  have hlp0 : lp ≠ 0 := by
    intro h0
    have : (0 : ℝ) < lp := by rw [hlp]; positivity
    rw [h0] at this; simp at this
  set fB : sob_Blk 4 L N (j + 1) → ℝ := fun B => norm_PhiA lp (L ^ (j + 1) : ℕ) P (sob_nbd k B) (sob_cht k B) φ ^ 2 with hfB
  set fb : sob_Blk 4 L N j → ℝ := fun b => norm_PhiA l (L ^ j : ℕ) P (sob_nbd k b) (sob_cht k b) φ ^ 2 with hfb
  have hR : 0 < L ^ j := pow_pos hL0 j
  have h1 : ∀ B, ∀ b ∈ sob_sub B, fb b ≤ C ^ 2 * ((L : ℝ) ^ 6)⁻¹ * fB B := by
    intro B b hb
    have h2 := H (L ^ N) (L ^ j) L hR hL0 (by
        refine le_trans ?_ hW
        rw [pow_succ']
        nlinarith [Nat.zero_le (k * L ^ j)]) (by rw [← pow_succ']; exact hW) (sob_co b) (sob_co B)
      (sob_co_sub hb) l lp hl hlp0 φ
    rw [← pow_succ'] at h2
    have h3 : C * ((lp : ℝ) / l * ((L : ℝ) ^ 2)⁻¹) = C * ((L : ℝ) ^ 3)⁻¹ := by rw [hlp]; field_simp
    rw [h3] at h2
    have h4 := pow_le_pow_left₀ (apply_nonneg _ _) h2 2
    refine h4.trans (le_of_eq ?_)
    simp only [hfB, sob_nbd, sob_cht]
    rw [mul_pow, mul_pow]
    congr 2
    rw [← inv_pow, ← inv_pow, ← pow_mul]
  have hfB0 : ∀ B, 0 ≤ fB B := fun B => sq_nonneg _
  have hfb0 : ∀ b, 0 ≤ fb b := fun b => sq_nonneg _
  have h2 : ∑ b ∈ X, fb b ≤ C ^ 2 * ((L : ℝ) ^ 2)⁻¹ * ∑ B ∈ sob_clos X, fB B := by
    have hsub : X ⊆ (sob_clos X).biUnion sob_sub := by
      intro b hb
      have hlt : ∀ i, (b i : ℕ) / L < L ^ (N - (j + 1)) := fun i => by
        rw [Nat.div_lt_iff_lt_mul hL0, ← pow_succ, show N - (j + 1) + 1 = N - j by omega]; exact (b i).2
      have h3 : b ∈ sob_sub (fun i => ⟨(b i : ℕ) / L, hlt i⟩ : sob_Blk 4 L N (j + 1)) := sob_mem_sub.2 fun i => rfl
      exact Finset.mem_biUnion.2 ⟨_, by simp only [sob_clos, mem_filter, mem_univ, true_and]; exact ⟨b, hb, h3⟩, h3⟩
    calc ∑ b ∈ X, fb b ≤ ∑ b ∈ (sob_clos X).biUnion sob_sub, fb b :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hfb0 b
      _ = ∑ B ∈ sob_clos X, ∑ b ∈ sob_sub B, fb b := Finset.sum_biUnion fun B _ B' _ h => sob_sub_disj h
      _ ≤ ∑ B ∈ sob_clos X, ∑ _b ∈ sob_sub B, C ^ 2 * ((L : ℝ) ^ 6)⁻¹ * fB B :=
          Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun b hb => h1 B b hb
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.sum_const, sob_sub_card hj, nsmul_eq_mul]; push_cast; field_simp
  rw [norm_Gt, norm_Gt, ← Real.exp_mul]
  refine Real.exp_le_exp.2 ?_
  have hS0 : 0 ≤ ∑ B ∈ sob_clos X, fB B := Finset.sum_nonneg fun B _ => hfB0 B
  have h3 : (∑ b ∈ X, fb b) * q ≤ ∑ B ∈ sob_clos X, fB B := by
    calc (∑ b ∈ X, fb b) * q ≤ C ^ 2 * ((L : ℝ) ^ 2)⁻¹ * (∑ B ∈ sob_clos X, fB B) * q := by gcongr
      _ = (C ^ 2 * q) * ((L : ℝ) ^ 2)⁻¹ * ∑ B ∈ sob_clos X, fB B := by ring
      _ ≤ (L : ℝ) ^ 2 * ((L : ℝ) ^ 2)⁻¹ * ∑ B ∈ sob_clos X, fB B := by gcongr
      _ = _ := by rw [mul_inv_cancel₀ (by positivity), one_mul]
  change 1 / 2 * (∑ b ∈ X, fb b) * q ≤ 1 / 2 * ∑ B ∈ sob_clos X, fB B
  linarith

variable {k₀ g gp : ℝ} {h hp : ℝ≥0}

/-- **Lemma 6 (b)**: `log H_j(X) = L² (g/g₊)^(1/2) log H_+(X)`. -/
theorem sob_lemma6b (hj : j + 1 ≤ N) (hk : 0 < k₀) (hg : 0 < g) (hgp : 0 < gp)
    (hh : (h : ℝ) = k₀ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹)
    (hhp : (hp : ℝ) = k₀ * gp ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ (j + 1))⁻¹) (κ : ℝ)
    (X : Finset (sob_Blk 4 L N (j + 1))) (φ : norm_Site 4 (L ^ N) → ℝ) :
    Real.log (norm_H κ h sob_blk (X.biUnion sob_sub) fun _ => φ)
      = (L : ℝ) ^ 2 * (g / gp) ^ (1 / 2 : ℝ) * Real.log (norm_H κ hp sob_blk X fun _ => φ) := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [norm_H, norm_H, Real.log_exp, Real.log_exp, Finset.sum_biUnion fun B _ B' _ h => sob_sub_disj h]
  have h1 : ∀ B ∈ X, ∑ b ∈ sob_sub B, norm_avg (sob_blk b) h φ
      = (L : ℝ) ^ 2 * (g / gp) ^ (1 / 2 : ℝ) * norm_avg (sob_blk B) hp φ := fun B _ =>
    norm_H_scale (sob_blk_union hj B) (fun b _ b' _ h => sob_blk_disj (by omega) h)
      (fun b _ => sob_blk_card (by omega) b) (sob_sub_card hj B) hL (by positivity) hg hgp (Lj := (L : ℝ) ^ j)
      (by positivity) hk hh (by rw [hhp, pow_succ']) φ
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; ring

/-- **Lemma 6 (b)**, consequence: `H_j(X)^(1/q) ≤ H_+(X)^r` if `L² ≥ √2 q r`. -/
theorem sob_lemma6b' (hj : j + 1 ≤ N) (hk : 0 < k₀) (hg : 0 < g) (hgp : 0 < gp) (hggp : gp ≤ 2 * g)
    (hh : (h : ℝ) = k₀ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹)
    (hhp : (hp : ℝ) = k₀ * gp ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ (j + 1))⁻¹) {κ q r : ℝ} (hκ : 0 ≤ κ) (hq : 0 < q)
    (hL2 : √2 * q * r ≤ (L : ℝ) ^ 2)
    (X : Finset (sob_Blk 4 L N (j + 1))) (φ : norm_Site 4 (L ^ N) → ℝ) :
    norm_H κ h sob_blk (X.biUnion sob_sub) (fun _ => φ) ^ (1 / q) ≤ norm_H κ hp sob_blk X (fun _ => φ) ^ r := by
  have hp1 : 0 < norm_H κ h sob_blk (X.biUnion sob_sub) fun _ => φ := Real.exp_pos _
  have hp2 : 0 < norm_H κ hp sob_blk X fun _ => φ := Real.exp_pos _
  rw [Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos hp2, sob_lemma6b hj hk hg hgp hh hhp]
  refine Real.exp_le_exp.2 ?_
  have h1 : Real.log (norm_H κ hp sob_blk X fun _ => φ) ≤ 0 := by
    rw [norm_H, Real.log_exp]
    have : 0 ≤ ∑ b ∈ X, norm_avg (sob_blk b) hp φ := Finset.sum_nonneg fun _ _ => norm_avg_nonneg _ _ _
    nlinarith
  have h2 : r ≤ (L : ℝ) ^ 2 * (g / gp) ^ (1 / 2 : ℝ) * (1 / q) := by
    have h2 : (0 : ℝ) < √2 := by positivity
    have h1 : (√2)⁻¹ ≤ (g / gp) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) hgp]; linarith
    calc r = √2 * q * r * (√2)⁻¹ * (1 / q) := by field_simp
      _ ≤ (L : ℝ) ^ 2 * (g / gp) ^ (1 / 2 : ℝ) * (1 / q) := by gcongr
  nlinarith

omit [NeZero L] in
theorem sob_clos_sub (X : Finset (sob_Blk d L N (j + 1))) : sob_clos (X.biUnion sob_sub) ⊆ X := by
  intro B hB
  simp only [sob_clos, mem_filter, mem_univ, true_and] at hB
  obtain ⟨b, hb, hbB⟩ := hB
  obtain ⟨B', hB', h2⟩ := Finset.mem_biUnion.1 hb
  by_cases h : B = B'
  · rwa [h]
  · exact absurd h2 (Finset.disjoint_left.1 (sob_sub_disj h) hbB)

omit [NeZero L] in
theorem sob_Gt_mono [NeZero M] {β : Type*} (l R : ℝ≥0) (P : ℕ) (nb : β → Set (norm_Site d M)) (c : β → norm_Site d M → Fin d → ℝ)
    {X Y : Finset β} (h : X ⊆ Y) (φ : norm_Site d M → ℝ) :
    norm_Gt l R P nb c X (fun _ => φ) ≤ norm_Gt l R P nb c Y fun _ => φ := by
  rw [norm_Gt, norm_Gt]
  gcongr

end blocks

/-- **Lemma 6**, conclusion: `𝒢_j^(q)(X) ≤ 𝒢_+^(1/r)(X)` for a union `X` of blocks of the next scale, if
`L² ≥ C q r`. The constant depends on `P` (and on `k = 16`) only. -/
theorem sob_lemma6_cG (P k : ℕ) (hP : 2 ≤ P) : ∃ C : ℝ, 0 < C ∧ ∀ (L N j : ℕ) [NeZero L], 2 ≤ L → j + 1 ≤ N →
    (2 * k + 1) * L ^ (j + 1) ≤ L ^ N → ∀ (k₀ g gp κ : ℝ), 0 < k₀ → 0 < g → 0 < gp → gp ≤ 2 * g → 0 ≤ κ →
    ∀ (h hp l lp : ℝ≥0), (h : ℝ) = k₀ * g ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ j)⁻¹ →
    (hp : ℝ) = k₀ * gp ^ (-1 / 4 : ℝ) * ((L : ℝ) ^ (j + 1))⁻¹ → l ≠ 0 → (lp : ℝ) = l / L →
    ∀ q r : ℝ, 0 < q → 0 < r → C * (q * r) ≤ (L : ℝ) ^ 2 →
    ∀ (X : Finset (sob_Blk 4 L N (j + 1))) (φ : norm_Site 4 (L ^ N) → ℝ),
      norm_cG κ h l (L ^ j : ℕ) P sob_blk (sob_nbd k) (sob_cht k) q (X.biUnion sob_sub) (fun _ => φ)
        ≤ norm_cG κ hp lp (L ^ (j + 1) : ℕ) P sob_blk (sob_nbd k) (sob_cht k) (1 / r) X fun _ => φ := by
  obtain ⟨C, hC, H⟩ := sob_lemma6a_reg P k hP
  refine ⟨max C √2, by positivity, ?_⟩
  intro L N j _ hL hj hW k₀ g gp κ hk hg hgp hggp hκ h hp l lp hh hhp hl hlp q r hq hr hLq X φ
  have hqr : 0 < q * r := by positivity
  have h1 := sob_lemma6b' hj hk hg hgp hggp hh hhp hκ hq (r := r)
    (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hqr.le).trans hLq) X φ
  have h2 := H L N j hL hj hW l lp hl hlp (q * r) hqr.le
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hqr.le).trans hLq) (X.biUnion sob_sub) φ
  have h3 := h2.trans (sob_Gt_mono lp _ P _ _ (sob_clos_sub X) φ)
  have hp1 : 0 < norm_Gt l (L ^ j : ℕ) P (sob_nbd k) (sob_cht k) (X.biUnion sob_sub) (fun _ => φ) := Real.exp_pos _
  have h4 : norm_Gt l (L ^ j : ℕ) P (sob_nbd k) (sob_cht k) (X.biUnion sob_sub) (fun _ => φ) ^ q
      ≤ norm_Gt lp (L ^ (j + 1) : ℕ) P (sob_nbd k) (sob_cht k) X (fun _ => φ) ^ (1 / r) := by
    have := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 1 / r)
    rwa [← Real.rpow_mul hp1.le, show q * r * (1 / r) = q by field_simp] at this
  rw [norm_cG, norm_cG, one_div_one_div]
  exact mul_le_mul h1 h4 (Real.rpow_nonneg hp1.le _) (Real.rpow_nonneg (Real.exp_pos _).le _)

end Rg
