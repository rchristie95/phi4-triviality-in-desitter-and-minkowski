module

public import DSTriviality.FlatCmp
public import DSTriviality.BridgePoint

/-!
# The critical two-point function at small coupling, point by point

`flat_pt`: if `(l/J²) log²(1 + H)` is small, then `4π² |v|² g₀(v)` is close to one for all sites `v` with `r₀ ≤ |v| ≤ H`.  The smeared statement `flat_cmp` is turned into a statement about points with the inequalities of
Messager and Miracle-Solé (`Mon.shift`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open DSTriviality DSTriviality.Flat DSTriviality.Exit
open DSTriviality.Current (Z4 zb mem_zb nrm nrm_zero le_nrm nrm_sub_comm le_nrm_sub nrm_sub_le nrm_pos nrm_le)
open DSTriviality.S4 (W W_pos W_two W_cont W_den)
open GS (nphi nphi_law)

set_option maxHeartbeats 1000000

namespace FlatTriviality

local notation "E4" => Fin 4 → ℝ

/-- The square of the Euclidean norm. -/
noncomputable def sq2 (v : Z4) : ℝ := ∑ i, (v i : ℝ) ^ 2

lemma sq2_nn (v : Z4) : 0 ≤ sq2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sq2_low (v : Z4) : (nrm v : ℝ) ^ 2 ≤ sq2 v := by
  obtain ⟨i, hi⟩ : ∃ i, (v i).natAbs = nrm v := by
    obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) ⟨0, Finset.mem_univ _⟩ fun i => (v i).natAbs
    exact ⟨i, h.symm⟩
  rw [← hi, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  exact Finset.single_le_sum (f := fun i => (v i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma W_sq2 (a : ℝ) (v : Z4) : W (pt a v) = 2 / (1 + a ^ 2 * sq2 v) := by
  unfold W sq2 pt; rw [Finset.mul_sum]; simp only [mul_pow]

lemma g0_mon {l : ℝ} (hl : 0 < l) (mu : ℝ) : Mon (g0 l mu (Jc (nphi l mu))) := by
  have M : Mon (GJ (nphi l mu) (Jc (nphi l mu))) := mon_of (nphi_law hl) (fin_phi hl mu _)
  have J0 : (0 : ℝ) ≤ Jc (nphi l mu) := NNReal.coe_nonneg _
  unfold g0
  refine ⟨fun x => mul_nonneg J0 (M.nonneg x), fun x y h => mul_le_mul_of_nonneg_left (M.mono x y h) J0, fun σ x => by rw [M.perm], fun i j L z a b c => mul_le_mul_of_nonneg_left (M.diag i j L z a b c) J0, fun y n => ?_⟩
  have := mul_nonneg J0 (M.conv y n)
  linarith

/-- The site next to `s v`. -/
noncomputable def rnd (s : ℝ) (v : Z4) : Z4 := fun j => ⌊s * v j⌋

lemma rnd_near (s : ℝ) (v : Z4) (j : Fin 4) : |(rnd s v j : ℝ) - s * v j| ≤ 1 := by
  unfold rnd
  rw [abs_le]; constructor <;> linarith [Int.floor_le (s * (v j : ℝ)), Int.lt_floor_add_one (s * (v j : ℝ))]

/-- The coordinates of a site close to `s v`. -/
lemma rnd_co {s : ℝ} (s0 : 0 ≤ s) (v z : Z4) {m : ℕ} (m1 : 1 ≤ m) (hz : nrm z ≤ m) (j : Fin 4) : |(|((rnd s v - z) j : ℝ)| - s * |(v j : ℝ)|)| ≤ 2 * m := by
  have h1 := rnd_near s v j
  have h2 : |(z j : ℝ)| ≤ m := by
    have h : ((z j).natAbs : ℝ) ≤ m := by exact_mod_cast (le_nrm z j).trans hz
    rwa [Nat.cast_natAbs, Int.cast_abs] at h
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  rw [← abs_of_nonneg s0, ← abs_mul, abs_of_nonneg s0]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [Pi.sub_apply]; push_cast
  calc _ = |((rnd s v j : ℝ) - s * v j) - z j| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith

/-- The Euclidean norm of a site close to `s v`. -/
lemma rnd_sq {s c : ℝ} (s0 : 0 ≤ s) (c0 : 0 < c) (v : Z4) (h : 4 / c ^ 2 ≤ sq2 v) : √(sq2 (rnd s v)) ≤ (s + c) * √(sq2 v) ∧ (s - c) * √(sq2 v) ≤ √(sq2 (rnd s v)) := by
  set x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i => (rnd s v i : ℝ) with hx
  set y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i => (v i : ℝ) with hy
  have nx : √(sq2 (rnd s v)) = ‖x‖ := by rw [EuclideanSpace.norm_eq]; simp [sq2, hx]
  have ny : √(sq2 v) = ‖y‖ := by rw [EuclideanSpace.norm_eq]; simp [sq2, hy]
  have d : ‖x - s • y‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    calc _ ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have := rnd_near s v i
          simp only [hx, hy, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) this
      _ = _ := by simp; norm_num
  have k : 2 ≤ c * ‖y‖ := by
    rw [← ny]
    have : 2 / c ≤ √(sq2 v) := Real.le_sqrt_of_sq_le (by rw [div_pow]; norm_num; exact h)
    rw [div_le_iff₀ c0] at this; linarith
  have ns : ‖s • y‖ = s * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s0]
  rw [nx, ny]
  have h1 := norm_sub_norm_le x (s • y)
  have h2 := norm_sub_norm_le (s • y) x
  rw [norm_sub_rev, ns] at h2
  rw [ns] at h1
  constructor <;> linarith

section shift
variable {G : Z4 → ℝ} (M : Mon G) {v z : Z4} {m : ℕ} (m1 : 1 ≤ m) (hz : nrm z ≤ m)
include M m1 hz

lemma max_co (v : Z4) : ∃ i, |(v i : ℝ)| = nrm v ∧ ∀ l, |(v l : ℝ)| ≤ nrm v := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) ⟨0, Finset.mem_univ _⟩ fun i => (v i).natAbs
  have e : ∀ l, |(v l : ℝ)| = ((v l).natAbs : ℝ) := fun l => by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨i, ?_, fun l => ?_⟩
  · rw [e]; exact_mod_cast h.symm
  · rw [e]; exact_mod_cast le_nrm v l

/-- A smaller site. -/
lemma sh_in {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 3 / 4) (h : 8 * (m : ℝ) ≤ c * nrm v) : G v ≤ G (rnd (1 - c) v - z) := by
  obtain ⟨i, hi, hl⟩ := max_co M m1 hz v
  have q := rnd_co (s := 1 - c) (by linarith) v z m1 hz
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine M.shift (i := i) (h := 2 * m) (by positivity) ?_ fun l _ => ?_
  · have := (abs_le.1 (q i)).2
    rw [hi] at this
    have : |((rnd (1 - c) v - z) i : ℝ)| ≤ |(v i : ℝ)| - 3 * (2 * m) := by rw [hi]; linarith
    exact_mod_cast this
  · have := (abs_le.1 (q l)).2
    have v0 := abs_nonneg (v l : ℝ)
    rcases le_or_gt (2 * (m : ℝ)) (c * |(v l : ℝ)|) with k | k
    · left
      have : |((rnd (1 - c) v - z) l : ℝ)| ≤ |(v l : ℝ)| := by linarith
      exact_mod_cast this
    · right
      constructor
      · have : |((rnd (1 - c) v - z) l : ℝ)| ≤ |(v l : ℝ)| + 2 * m := by nlinarith
        exact_mod_cast this
      · have : |(v l : ℝ)| + 2 * m ≤ |(v i : ℝ)| - 3 * (2 * m) := by
          rw [hi]
          rcases c0.eq_or_lt with e | c0
          · rw [← e] at h k; linarith [abs_nonneg (v l : ℝ), (show (1:ℝ) ≤ m by exact_mod_cast m1)]
          have a1 : 4 * |(v l : ℝ)| ≤ nrm v := by
            by_contra n
            have := mul_lt_mul_of_pos_left (not_le.1 n) c0
            linarith
          have n0 : (0 : ℝ) ≤ nrm v := Nat.cast_nonneg _
          nlinarith
        exact_mod_cast this

/-- A larger site. -/
lemma sh_out {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1 / 2) (h : 8 * (m : ℝ) ≤ c * nrm v) : G (rnd (1 + c) v - z) ≤ G v := by
  obtain ⟨i, hi, hl⟩ := max_co M m1 hz v
  have q := rnd_co (s := 1 + c) (by linarith) v z m1 hz
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  refine M.shift (i := i) (h := 2 * m) (by positivity) ?_ fun l _ => ?_
  · have := (abs_le.1 (q i)).1
    rw [hi] at this
    have : |(v i : ℝ)| ≤ |((rnd (1 + c) v - z) i : ℝ)| - 3 * (2 * m) := by rw [hi]; linarith
    exact_mod_cast this
  · have u := abs_le.1 (q l)
    have ui := (abs_le.1 (q i)).1
    rw [hi] at ui
    have v0 := abs_nonneg (v l : ℝ)
    rcases le_or_gt (2 * (m : ℝ)) (c * |(v l : ℝ)|) with k | k
    · left
      have : |(v l : ℝ)| ≤ |((rnd (1 + c) v - z) l : ℝ)| := by linarith
      exact_mod_cast this
    · right
      constructor
      · have : |(v l : ℝ)| ≤ |((rnd (1 + c) v - z) l : ℝ)| + 2 * m := by nlinarith
        exact_mod_cast this
      · have : |((rnd (1 + c) v - z) l : ℝ)| + 2 * m ≤ |((rnd (1 + c) v - z) i : ℝ)| - 3 * (2 * m) := by
          rcases c0.eq_or_lt with e | c0
          · rw [← e] at h; linarith
          have a1 : 4 * |(v l : ℝ)| ≤ nrm v := by
            by_contra n
            have := mul_lt_mul_of_pos_left (not_le.1 n) c0
            linarith
          have n0 : (0 : ℝ) ≤ nrm v := Nat.cast_nonneg _
          nlinarith
        exact_mod_cast this

end shift

/-! ### The limit at a point -/

/-- The sum in `ℤ⁴` over a finite set of end points. -/
lemma Ug_tend {l mu : ℝ} (hl : 0 < l) {J : ℝ≥0} (h : Z4 → ℝ) (x : Z4) (s : Finset Z4) : Tendsto (fun M => ∑ v ∈ s, gg l mu J (zb M) x v * h v) atTop (𝓝 (∑ v ∈ s, g0 l mu J (x - v) * h v)) :=
  tendsto_finsetSum _ fun v _ => (gg_lim hl x v).mul_const _

lemma arith_up {η Q p : ℝ} (hη : 0 < η) (h1 : η ≤ 1) (Q0 : 0 < Q) (hp : 3 < p) {c : ℝ} (hc : c = η / 64) {w e : ℝ} (hw : w * (1 + ((1 - 2 * c) ^ 2 * Q)) ≤ 2) (he : e * Q ≤ η / 8) {g : ℝ} (hg : g * (8 * p ^ 2 - η) ≤ w + e) (g0 : 0 ≤ g) :
    4 * p ^ 2 * (g * Q) ≤ 1 + η := by
  have p9 : 9 < p ^ 2 := by nlinarith
  have w0 : w * Q ≤ 2 * (1 + η / 8) := by
    have a : 1 ≤ (1 - 2 * c) ^ 2 * (1 + 8 * c) := by rw [hc]; nlinarith [sq_nonneg η, mul_pos hη hη, mul_pos (mul_pos hη hη) hη]
    rcases le_or_gt w 0 with k | k
    · have := mul_nonneg_of_nonpos_of_nonpos k (neg_nonpos.2 Q0.le); nlinarith
    have b : w * ((1 - 2 * c) ^ 2 * Q) ≤ 2 := by nlinarith
    have c' : w * Q ≤ w * Q * ((1 - 2 * c) ^ 2 * (1 + 8 * c)) := le_mul_of_one_le_right (by positivity) a
    have d : 0 ≤ 1 + 8 * c := by rw [hc]; positivity
    have := mul_le_mul_of_nonneg_right b d
    calc _ ≤ _ := c'
      _ = w * ((1 - 2 * c) ^ 2 * Q) * (1 + 8 * c) := by ring
      _ ≤ _ := this
      _ = _ := by rw [hc]; ring
  have hq := mul_le_mul_of_nonneg_right hg Q0.le
  have gQ : 0 ≤ g * Q := by positivity
  have h2 : g * Q * (8 * p ^ 2 - η) ≤ 2 + 3 * η / 8 := by nlinarith
  have h3 : g * Q ≤ 1 := by nlinarith
  nlinarith

lemma arith_low {η Q p : ℝ} (hη : 0 < η) (h1 : η ≤ 1) (hp : 3 < p) {c : ℝ} (hc : c = η / 64) (hQ : 16 / η ≤ Q) {w e : ℝ} (hw : 2 ≤ w * (1 + ((1 + 2 * c) ^ 2 * Q))) (he : e * Q ≤ η / 8) {g : ℝ} (hg : w - e ≤ g * (8 * p ^ 2 + η)) :
    1 - η ≤ 4 * p ^ 2 * (g * Q) := by
  have p9 : 9 < p ^ 2 := by nlinarith
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  rw [div_le_iff₀ hη] at hQ
  have q : 1 + (1 + 2 * c) ^ 2 * Q ≤ Q * (1 + η / 4) := by rw [hc]; nlinarith [mul_pos hη hη, mul_pos (mul_pos hη hη) Q0, mul_pos hη Q0, mul_le_mul_of_nonneg_right h1 (mul_pos hη Q0).le]
  have w1 : 2 * (1 - η / 4) ≤ w * Q := by
    have w0 : 0 < w := by
      by_contra n
      have : w * (1 + (1 + 2 * c) ^ 2 * Q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 n) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left q w0.le
    have h : 2 ≤ w * Q * (1 + η / 4) := by linarith
    have : 0 < w * Q := by positivity
    nlinarith [mul_pos hη hη]
  have hq := mul_le_mul_of_nonneg_right hg Q0.le
  rcases le_or_gt 1 (4 * p ^ 2 * (g * Q)) with k | k
  · linarith
  have : g * Q * η ≤ η / 36 := by
    rcases le_or_gt (g * Q) 0 with n | n
    · nlinarith
    · have : g * Q ≤ 1 / 36 := by nlinarith
      nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **The critical two-point function at small coupling, point by point.** -/
theorem flat_pt {C : ℝ} (I : ∀ {l : ℝ}, 0 < l → ∀ mu, IR l mu (Jc (nphi l mu)) C) {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) : ∃ r₀ κ0 : ℝ, 0 < r₀ ∧ 0 < κ0 ∧ ∀ {l mu H : ℝ}, 0 < l → l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + H)) ^ 2 ≤ κ0 →
      ∀ v : Z4, r₀ ≤ nrm v → nrm v ≤ H → |4 * Real.pi ^ 2 * (g0 l mu (Jc (nphi l mu)) v * sq2 v) - 1| ≤ η := by
  have C1 := (I one_pos 0).one
  set c := η / 64 with hc
  have c0 : 0 < c := by positivity
  set d := c / 8 with hd
  have d0 : 0 < d := by positivity
  set η' := η / (2 ^ 9 * C) with hη'
  have η'0 : 0 < η' := by positivity
  have η'η : η' ≤ η := div_le_self η0.le (by nlinarith)
  obtain ⟨a1, a10, a11, hup⟩ := hW_sum η'0
  obtain ⟨a2, K', a20, a21, K'0, hlo⟩ := ball_riem (g := fun x => W x ^ 3) (W_cont.pow 3) (by norm_num) (W_dec' 3) (fun x => (pow_pos (W_pos x) 3).le) (half_pos η'0)
  -- the scale of the source
  obtain ⟨ε, ε0, ε1, ε2, ε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 2 * K' * ε ≤ d ∧ 2 ^ 24 * C * ε ^ 2 ≤ η * d ^ 6 := by
    refine ⟨min (1 / 4) (min (d / (2 * K')) (η * d ^ 6 / (2 ^ 24 * C))), by positivity, min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right (1 / 4) (min (d / (2 * K')) (η * d ^ 6 / (2 ^ 24 * C)))).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    · set e := min (1 / 4) (min (d / (2 * K')) (η * d ^ 6 / (2 ^ 24 * C)))
      have e0 : 0 < e := by positivity
      have e1 : e ≤ 1 / 4 := min_le_left _ _
      have : e ≤ η * d ^ 6 / (2 ^ 24 * C) := (min_le_right (1 / 4) (min (d / (2 * K')) (η * d ^ 6 / (2 ^ 24 * C)))).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      have k2 : e ^ 2 ≤ e := by nlinarith
      have := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 2 ^ 24 * C)
      linarith
  have ε16 : ε ^ 2 ≤ η / 16 := by
    have d1 : d ≤ 1 := by rw [hd, hc]; linarith
    have : d ^ 6 ≤ 1 := pow_le_one₀ d0.le d1
    have : η * d ^ 6 ≤ η := mul_le_of_le_one_right η0.le this
    have : 2 ^ 24 * 1 * ε ^ 2 ≤ 2 ^ 24 * C * ε ^ 2 := by gcongr
    have := sq_nonneg ε
    linarith
  set ηc := ε ^ 2 * η / 2 ^ 7 with hηc
  have ηc0 : 0 < ηc := by positivity
  obtain ⟨K, κ0, a₀, RK, κ00, a₀0, a₀1, hcmp⟩ := flat_cmp I (R := 4 / ε) (by positivity) ηc0
  refine ⟨max (max (2 / d) (2 / c)) (1 / (ε * min a₀ (min a1 a2))), κ0, by positivity, κ00, ?_⟩
  intro l mu H hl hκ v hv vH
  set L : ℝ := ((nrm v : ℕ) : ℝ) with hL
  have L1 : 2 / d ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hv
  have L2 : 2 / c ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hv
  have L3 : 1 / (ε * min a₀ (min a1 a2)) ≤ L := (le_max_right _ _).trans hv
  have L0 : 0 < L := lt_of_lt_of_le (by positivity) L1
  set a := 1 / (ε * L) with ha
  have a0 : 0 < a := by positivity
  have am : a ≤ min a₀ (min a1 a2) := by
    rw [div_le_iff₀ (by positivity)] at L3
    rw [ha, div_le_iff₀ (by positivity)]; linarith
  have h1 : a ≤ a₀ := am.trans (min_le_left _ _)
  have h2 : a ≤ a1 := am.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : a ≤ a2 := am.trans ((min_le_right _ _).trans (min_le_right _ _))
  have aL : a * L = 1 / ε := by rw [ha]; field_simp
  have hκ' : l / (Jc (nphi l mu) : ℝ) ^ 2 * (1 + Real.log (1 + 1 / a)) ^ 2 ≤ κ0 := by
    refine le_trans ?_ hκ
    have e : 1 / a ≤ H := by
      rw [ha, one_div_one_div]; nlinarith
    have : 0 ≤ Real.log (1 + 1 / a) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    gcongr
  set J := Jc (nphi l mu) with hJ
  have M := g0_mon hl mu
  rw [← hJ] at M
  -- the size of the ball
  set m := ⌊d * L⌋₊ with hm
  have dL : 2 ≤ d * L := by rw [div_le_iff₀ d0] at L1; linarith
  have m1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have ml : (m : ℝ) ≤ d * L := Nat.floor_le (by positivity)
  have mu' : d * L / 2 ≤ m := by have := Nat.lt_floor_add_one (d * L); rw [← hm] at this; linarith
  have m0 : (0 : ℝ) < m := by linarith
  have m8 : 8 * (m : ℝ) ≤ c * L := by rw [hd] at ml; linarith
  have c12 : c ≤ 1 / 64 := by rw [hc]; linarith
  -- the Euclidean norm
  set q := √(sq2 v) with hq
  have qq : q ^ 2 = sq2 v := Real.sq_sqrt (sq2_nn v)
  have Lq := sq2_low v
  rw [← hL] at Lq
  have qL : sq2 v ≤ 4 * L ^ 2 := sq_nrm v
  have c4 : 4 / c ^ 2 ≤ sq2 v := by
    refine le_trans ?_ Lq
    calc 4 / c ^ 2 = (2 / c) ^ 2 := by ring
      _ ≤ _ := by gcongr
  set Q := a ^ 2 * sq2 v with hQ
  have Q1 : 1 / ε ^ 2 ≤ Q := by
    calc 1 / ε ^ 2 = (a * L) ^ 2 := by rw [aL, div_pow, one_pow]
      _ = a ^ 2 * L ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left Lq (sq_nonneg a)
  have Q2 : Q ≤ 4 / ε ^ 2 := by
    calc Q ≤ a ^ 2 * (4 * L ^ 2) := mul_le_mul_of_nonneg_left qL (sq_nonneg a)
      _ = 4 * (a * L) ^ 2 := by ring
      _ = _ := by rw [aL, div_pow, one_pow]; ring
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) Q1
  have p3 : 3 < Real.pi := Real.pi_gt_three
  have norms : ∀ {s : ℝ}, 0 ≤ s → s ≤ 3 / 2 → a * nrm (rnd s v) ≤ 4 / ε := fun {s} s0 s1 => by
    have h : ∀ j, |(rnd s v j : ℝ)| ≤ 2 * L := fun j => by
      have k1 := rnd_near s v j
      have k2 : |(v j : ℝ)| ≤ L := (max_co M m1 (z := 0) (by rw [nrm_zero]; omega) v).choose_spec.2 j
      have L4 : 2 ≤ L := by
        have : 2 / c ≥ 2 := by rw [ge_iff_le, le_div_iff₀ c0]; linarith
        linarith
      have k3 : |s * (v j : ℝ)| ≤ 3 / 2 * L := by
        rw [abs_mul, abs_of_nonneg s0]; exact mul_le_mul s1 k2 (abs_nonneg _) (by norm_num)
      have := abs_sub_abs_le_abs_sub (rnd s v j : ℝ) (s * v j)
      linarith
    obtain ⟨i, hi, -⟩ := max_co M m1 (z := 0) (by rw [nrm_zero]; omega) (rnd s v)
    rw [← hi]
    calc _ ≤ a * (2 * L) := mul_le_mul_of_nonneg_left (h i) a0.le
      _ = 2 / ε := by rw [← mul_assoc, mul_comm a 2, mul_assoc, aL]; ring
      _ ≤ _ := by gcongr; norm_num
  have cl : ∀ {x : Z4}, a * nrm x ≤ 4 / ε → ∀ᶠ n in atTop, |Ug l mu J (zb n) (hW a) x - W (pt a x)| ≤ ηc := fun {x} hx => by
    filter_upwards [eventually_ge_atTop ⌊K / a⌋₊] with n hn
    refine hcmp hl a0 h1 hκ' (fun y hy => mem_zb.2 (le_trans (Nat.le_floor ?_) hn)) x hx
    rw [le_div_iff₀ a0]; linarith
  set g := g0 l mu J v / a ^ 2 with hg
  have g00 : 0 ≤ g := div_nonneg (g0_nn hl _) (by positivity)
  have goal : g0 l mu J v * sq2 v = g * Q := by rw [hg, hQ]; field_simp
  have small : ηc * Q ≤ η / 2 ^ 5 := by
    calc _ ≤ ηc * (4 / ε ^ 2) := by gcongr
      _ = _ := by rw [hηc]; field_simp; norm_num
  rw [goal, abs_le]
  constructor
  · -- from below
    set x := rnd (1 + c) v with hx
    have xK := norms (s := 1 + c) (by linarith) (by linarith)
    set S' := 2 * η' / a ^ 2 with hS'
    set e := ηc + (2 * a ^ 2 * (4 / (a * m) ^ 2) ^ 3 * (C * (⌈L⌉₊ : ℝ) ^ 2) + C / (⌈L⌉₊ : ℝ) ^ 2 * S') with he
    have key : W (pt a x) - e ≤ g * (8 * Real.pi ^ 2 + η) := by
      obtain ⟨n, hn, nm⟩ := ((cl xK).and (eventually_ge_atTop m)).exists
      have u := (abs_le.1 hn).1
      classical
      have sp : Ug l mu J (zb n) (hW a) x ≤ g0 l mu J v * ∑ z ∈ zb m, hW a z + Ug l mu J (zb n) (fun z => if z ∈ zb m then 0 else hW a z) x := by
        unfold Ug
        have sub : zb m ⊆ zb n := fun z hz => mem_zb.2 ((mem_zb.1 hz).trans nm)
        have : ∑ z ∈ zb m, gg l mu J (zb n) x z * hW a z ≤ g0 l mu J v * ∑ z ∈ zb m, hW a z := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right ((gg_le hl _ x z).trans (sh_out M m1 (mem_zb.1 hz) c0.le (by linarith) m8)) (hW_nn a z)
        refine le_trans (le_of_eq ?_) (add_le_add_left this _)
        rw [← Finset.sum_filter_add_sum_filter_not (zb n) (· ∈ zb m) fun z => gg l mu J (zb n) x z * hW a z, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 sub, Finset.sum_filter]
        congr 1
        exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp_all
      have near : ∑ z ∈ zb m, hW a z ≤ (8 * Real.pi ^ 2 + η) / a ^ 2 := by
        rw [le_div_iff₀ (by positivity), mul_comm]; exact (hup a a0 h2 (zb m)).trans (by linarith)
      have tail : ∑ z ∈ zb n, (if z ∈ zb m then 0 else hW a z) ≤ S' := by
        have e1 : ∑ z ∈ zb n, (if z ∈ zb m then 0 else hW a z) = ∑ z ∈ zb n, hW a z - ∑ z ∈ zb m, hW a z := by
          have sub : zb m ⊆ zb n := fun z hz => mem_zb.2 ((mem_zb.1 hz).trans nm)
          rw [← Finset.sum_sdiff sub (f := hW a), add_sub_cancel_right, ← Finset.sum_sdiff sub, Finset.sum_eq_zero (s := zb m) fun z hz => ite_eq_left hz, add_zero]
          exact Finset.sum_congr rfl fun z hz => ite_eq_right (Finset.mem_sdiff.1 hz).2
        have b := hup a a0 h2 (zb n)
        have b' := hlo a a0 h3 (zb m) fun k hk => mem_zb.2 (by
          have : a * nrm k ≤ a * m := hk.trans (by
            calc K' ≤ d / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
              _ = a * L * d / 2 := by rw [aL]; field_simp
              _ = a * (d * L / 2) := by ring
              _ ≤ _ := by gcongr)
          exact_mod_cast le_of_mul_le_mul_left this a0)
        rw [S4.W3_val] at b'
        have e2 : a ^ 2 * ∑ v ∈ zb m, hW a v = 2 * (a ^ 4 * ∑ k ∈ zb m, W (pt a k) ^ 3) := by unfold hW; rw [← Finset.mul_sum]; ring
        rw [e1, hS', le_div_iff₀ (by positivity)]
        linarith
      have far := Ug_ir hl (I hl mu) (zb n) (h := fun z => if z ∈ zb m then 0 else hW a z) (fun z => by split_ifs; exacts [le_rfl, hW_nn a z]) x (m := ⌈L⌉₊) (Nat.one_le_ceil_iff.2 L0) (s := 2 * a ^ 2 * (4 / (a * m) ^ 2) ^ 3) (fun z _ => by
        split_ifs with k
        · positivity
        · unfold hW
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (W_pos _).le (W_far a0 (by positivity) ?_) 3) (by positivity)
          have : m ≤ nrm z := by rw [mem_zb] at k; omega
          have : (m : ℝ) ≤ nrm z := by exact_mod_cast this
          gcongr) tail
      have n1 : g0 l mu J v * ∑ z ∈ zb m, hW a z ≤ g * (8 * Real.pi ^ 2 + η) := by
        calc _ ≤ g0 l mu J v * ((8 * Real.pi ^ 2 + η) / a ^ 2) := mul_le_mul_of_nonneg_left near (g0_nn hl _)
          _ = _ := by rw [hg]; ring
      rw [he]; linarith
    have hw : 2 ≤ W (pt a x) * (1 + ((1 + 2 * c) ^ 2 * Q)) := by
      have r := (rnd_sq (s := 1 + c) (by linarith) c0 v c4).1
      have r' : sq2 x ≤ (1 + 2 * c) ^ 2 * sq2 v := by
        rw [← qq, ← mul_pow, ← Real.sq_sqrt (sq2_nn x)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (r.trans (le_of_eq (by rw [hq]; ring))) 2
      have : 2 = W (pt a x) * (1 + a ^ 2 * sq2 x) := by rw [W_sq2]; have := sq2_nn x; field_simp
      calc 2 = _ := this
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (W_pos _).le
          have := mul_le_mul_of_nonneg_left r' (sq_nonneg a)
          rw [hQ]; linarith
    have hee : e * Q ≤ η / 8 := by
      have lc : (⌈L⌉₊ : ℝ) ≤ 2 * L := by
        have := (Nat.ceil_lt_add_one L0.le).le
        have : 1 ≤ L := by
          have : 1 ≤ 2 / c := by rw [le_div_iff₀ c0]; linarith
          linarith
        linarith
      have lc' : L ≤ ⌈L⌉₊ := Nat.le_ceil L
      have t1 : 2 * a ^ 2 * (4 / (a * m) ^ 2) ^ 3 * (C * (⌈L⌉₊ : ℝ) ^ 2) * Q ≤ η / 2 ^ 5 := by
        have : a * (d * L / 2) = d / (2 * ε) := by
          calc _ = a * L * d / 2 := by ring
            _ = _ := by rw [aL]; field_simp
        calc _ ≤ 2 * a ^ 2 * (4 / (a * (d * L / 2)) ^ 2) ^ 3 * (C * (2 * L) ^ 2) * (4 / ε ^ 2) := by gcongr
          _ = 2 * (4 / (a * (d * L / 2)) ^ 2) ^ 3 * (C * 4) * (a * L) ^ 2 * (4 / ε ^ 2) := by ring
          _ = 2 ^ 17 * C * ε ^ 2 / d ^ 6 := by rw [this, aL]; field_simp; norm_num
          _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [(by positivity : 0 ≤ C * ε ^ 2)]
      have t2 : C / (⌈L⌉₊ : ℝ) ^ 2 * S' * Q ≤ η / 2 ^ 5 := by
        calc _ ≤ C / L ^ 2 * S' * (4 / ε ^ 2) := by gcongr
          _ = 8 * C * η' * (1 / (a * L) ^ 2) / ε ^ 2 := by rw [hS']; field_simp; norm_num
          _ = 8 * C * η' := by rw [aL]; field_simp
          _ ≤ _ := by rw [hη']; have : 8 * C * (η / (2 ^ 9 * C)) = η / 2 ^ 6 := by field_simp; norm_num
                      rw [this]; linarith
      rw [he]
      have : (ηc + (2 * a ^ 2 * (4 / (a * m) ^ 2) ^ 3 * (C * (⌈L⌉₊ : ℝ) ^ 2) + C / (⌈L⌉₊ : ℝ) ^ 2 * S')) * Q = ηc * Q + 2 * a ^ 2 * (4 / (a * m) ^ 2) ^ 3 * (C * (⌈L⌉₊ : ℝ) ^ 2) * Q + C / (⌈L⌉₊ : ℝ) ^ 2 * S' * Q := by ring
      rw [this]; linarith
    have := arith_low η0 η1 p3 hc (Q := Q) (le_trans (by rw [div_le_div_iff₀ η0 (by positivity)]; linarith) Q1) hw hee key
    linarith
  · -- from above
    set x := rnd (1 - c) v with hx
    have xK := norms (s := 1 - c) (by linarith) (by linarith)
    have key : g * (8 * Real.pi ^ 2 - η) ≤ W (pt a x) + ηc := by
      have b1 : ∑ z ∈ zb m, g0 l mu J (x - z) * hW a z ≤ W (pt a x) + ηc := by
        refine le_of_tendsto (Ug_tend hl (hW a) x (zb m)) ?_
        filter_upwards [cl xK, eventually_ge_atTop m] with n hn nm
        have : ∑ z ∈ zb m, gg l mu J (zb n) x z * hW a z ≤ Ug l mu J (zb n) (hW a) x :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => mem_zb.2 ((mem_zb.1 hz).trans nm)) fun z _ _ => mul_nonneg (gg_nn hl _ _ _) (hW_nn a z)
        linarith [(abs_le.1 hn).2]
      have b2 : g0 l mu J v * ∑ z ∈ zb m, hW a z ≤ ∑ z ∈ zb m, g0 l mu J (x - z) * hW a z := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (sh_in M m1 (mem_zb.1 hz) c0.le (by linarith) m8) (hW_nn a z)
      have b3 := hlo a a0 h3 (zb m) fun k hk => mem_zb.2 (by
        have : a * nrm k ≤ a * m := hk.trans (by
          calc K' ≤ d / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
            _ = a * L * d / 2 := by rw [aL]; field_simp
            _ = a * (d * L / 2) := by ring
            _ ≤ _ := by gcongr)
        exact_mod_cast le_of_mul_le_mul_left this a0)
      rw [S4.W3_val] at b3
      have e2 : a ^ 2 * ∑ v ∈ zb m, hW a v = 2 * (a ^ 4 * ∑ k ∈ zb m, W (pt a k) ^ 3) := by unfold hW; rw [← Finset.mul_sum]; ring
      calc _ ≤ g * (a ^ 2 * ∑ z ∈ zb m, hW a z) := mul_le_mul_of_nonneg_left (by linarith) g00
        _ = g0 l mu J v * ∑ z ∈ zb m, hW a z := by rw [hg]; field_simp
        _ ≤ _ := b2.trans b1
    have hw : W (pt a x) * (1 + ((1 - 2 * c) ^ 2 * Q)) ≤ 2 := by
      have r := (rnd_sq (s := 1 - c) (by linarith) c0 v c4).2
      have r' : (1 - 2 * c) ^ 2 * sq2 v ≤ sq2 x := by
        rw [← qq, ← mul_pow, ← Real.sq_sqrt (sq2_nn x)]
        exact pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (le_trans (le_of_eq (by ring)) r) 2
      have : 2 = W (pt a x) * (1 + a ^ 2 * sq2 x) := by rw [W_sq2]; have := sq2_nn x; field_simp
      calc _ ≤ W (pt a x) * (1 + a ^ 2 * sq2 x) := by
            refine mul_le_mul_of_nonneg_left ?_ (W_pos _).le
            have := mul_le_mul_of_nonneg_left r' (sq_nonneg a)
            rw [hQ]; linarith
        _ = 2 := this.symm
    have := arith_up η0 η1 Q0 p3 hc hw (small.trans (by linarith)) key g00
    linarith

end FlatTriviality
