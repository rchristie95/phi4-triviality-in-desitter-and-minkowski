import DSTriviality.Theta

/-!
# The Fourier transform of the two-point function is equicontinuous away from zero

`Fh_mod`: a modulus of continuity for `Fh S` at the momenta `p ≠ 0` in the open cube `(-π, π)⁴`, with constants that depend only on two values of `Fh S` on the axis.
In one coordinate it follows from the fact that `(1 - cos p_i) Fh` is increasing.  A coordinate that is near `0` is exchanged for a large one with the diagonal mirrors.
-/

open Finset Filter Topology

namespace RealTime.Gap

open DSTriviality DSTriviality.Flat DSTriviality.Current DSTriviality.Hankel

/-- The point `k` on the first axis. -/
abbrev ax1 (k : ℝ) : Fin 4 → ℝ := ![k, 0, 0, 0]

lemma cos_ratio {s l : ℝ} (s0 : 0 ≤ s) (l1 : 1 ≤ l) (h : l * s ≤ Real.pi) : 1 - Real.cos (l * s) ≤ l ^ 2 * (1 - Real.cos s) := by
  have l0 : 0 < l := by linarith
  have e : ∀ x : ℝ, 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := fun x => by
    have := Real.cos_sq' (x / 2); have h2 := Real.cos_sq (x / 2); rw [show 2 * (x / 2) = x by ring] at h2; linarith
  have cc : ConcaveOn ℝ (Set.Icc 0 Real.pi) Real.sin := strictConcaveOn_sin_Icc.concaveOn
  have c := cc.2 (show l * s / 2 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩) (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show 0 ≤ 1 / l by positivity) (show 0 ≤ 1 - 1 / l by rw [sub_nonneg, div_le_one l0]; exact l1) (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at c
  rw [show 1 / l * (l * s / 2) = s / 2 by field_simp, one_div_mul_eq_div, div_le_iff₀ l0] at c
  have s1 : 0 ≤ Real.sin (l * s / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  rw [e, e]
  have := pow_le_pow_left₀ s1 c 2
  rw [mul_pow] at this; linarith

variable {S : Z4 → ℝ} (h : Fld S)
include h

/-- One large coordinate. -/
lemma Fh_ratio {p q : Fin 4 → ℝ} (i : Fin 4) (p0 : 0 < p i) (pq : p i ≤ q i) (hq : q i ≤ Real.pi) (ho : ∀ l, l ≠ i → p l = q l) : Fh S p ≤ (q i / p i) ^ 2 * Fh S q := by
  have c := cos_ratio (s := p i) (l := q i / p i) p0.le ((one_le_div p0).2 pq) (by rwa [div_mul_cancel₀ _ p0.ne'])
  rw [div_mul_cancel₀ _ p0.ne'] at c
  have m := Fh_mono h i (Real.cos_le_cos_of_nonneg_of_le_pi p0.le hq pq) ho
  have c1 : 0 < 1 - Real.cos (p i) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (pq.trans hq) p0
    rw [Real.cos_zero] at this; linarith
  have := m.trans (mul_le_mul_of_nonneg_right c (Fh_nonneg h q))
  exact le_of_mul_le_mul_left (by linarith) c1

/-- Values are bounded by the values on the axis. -/
lemma Fh_ax {p : Fin 4 → ℝ} {d : ℝ} (i : Fin 4) (d0 : 0 ≤ d) (h1 : d ≤ |p i|) (h2 : |p i| ≤ Real.pi) : Fh S p ≤ Fh S (ax1 d) := by
  refine (Fh_axis h p i).trans (Fh_anti h _ _ fun l => ?_)
  refine Fin.cases ?_ (fun l => ?_) l
  · exact cos_abs_le (show |d| ≤ |p i| by rwa [abs_of_nonneg d0]) h2
  · have : ∀ k : ℝ, (![k, 0, 0, 0] : Fin 4 → ℝ) l.succ = 0 := fun k => by fin_cases l <;> rfl
    change Real.cos (![p i, 0, 0, 0] l.succ) ≤ Real.cos (![d, 0, 0, 0] l.succ)
    rw [this, this]

/-- Exchange of a small increment between two coordinates. -/
lemma Fh_ex {x y e : ℝ} (r s : ℝ) (y0 : 0 ≤ y) (yx : y ≤ x) (e0 : 0 ≤ e) (xe : x + e ≤ Real.pi) :
    Fh S ![x + e, y, r, s] + Fh S ![Real.pi - x - e, Real.pi - y, r, s] ≤ Fh S ![x, y + e, r, s] + Fh S ![Real.pi - x, Real.pi - y - e, r, s] := by
  have k := h.dg.anti ![x + y + e, r, s] (p := x - y - e) (p' := x + e - y) (cos_abs_le (by rw [abs_of_nonneg (by linarith : 0 ≤ x + e - y), abs_le]; constructor <;> linarith) (by rw [abs_of_nonneg (by linarith)]; linarith))
  have e1 := dg_eq h (x + e - y) (x + y + e) r s
  have e2 := dg_eq h (x - y - e) (x + y + e) r s
  have c : ∀ a b a' b' : ℝ, Real.cos a = Real.cos a' → Real.cos b = Real.cos b' → Fh S ![a, b, r, s] = Fh S ![a', b', r, s] := fun a b a' b' h1 h2 =>
    Fh_cos h _ _ fun i => by fin_cases i; exacts [h1, h2, rfl, rfl]
  have ca : ∀ x, Real.cos (x + Real.pi) = Real.cos (Real.pi - x) := fun x => by rw [Real.cos_add_pi, Real.cos_pi_sub]
  have n1 : (x + e - y + (x + y + e)) / 2 = x + e := by ring
  have n2 : (x + e - y - (x + y + e)) / 2 = -y := by ring
  have n3 : (x - y - e + (x + y + e)) / 2 = x := by ring
  have n4 : (x - y - e - (x + y + e)) / 2 = -(y + e) := by ring
  rw [n1, n2, c (x + e) (-y) (x + e) y rfl (Real.cos_neg _), c (x + e + Real.pi) (-y + Real.pi) (Real.pi - x - e) (Real.pi - y) (by rw [ca, sub_sub]) (by ring_nf)] at e1
  rw [n3, n4, c x (-(y + e)) x (y + e) rfl (Real.cos_neg _), c (x + Real.pi) (-(y + e) + Real.pi) (Real.pi - x) (Real.pi - y - e) (ca _) (by ring_nf)] at e2
  linarith

/-- The modulus of continuity. -/
noncomputable def md (S : Z4 → ℝ) (d η e : ℝ) : ℝ := ((1 + e / d) ^ 2 - 1) * Fh S (ax1 d) + ((1 + e / η) ^ 2 - 1) * Fh S (ax1 η)

omit h in
lemma sq1_nonneg {e d : ℝ} (d0 : 0 < d) (e0 : 0 ≤ e) : 0 ≤ (1 + e / d) ^ 2 - 1 := by
  have : 0 ≤ e / d := by positivity
  nlinarith

lemma ratio_bd {p q : Fin 4 → ℝ} {d e : ℝ} (i : Fin 4) (d0 : 0 < d) (dp : d ≤ p i) (e0 : 0 ≤ e) (pq : q i = p i + e) (hq : q i ≤ Real.pi) (ho : ∀ l, l ≠ i → p l = q l) :
    Fh S p - Fh S q ≤ ((1 + e / d) ^ 2 - 1) * Fh S (ax1 d) := by
  have p0 := d0.trans_le dp
  have a := Fh_ratio h i p0 (by linarith) hq ho
  have b := Fh_ax h (p := q) i d0.le (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [abs_of_nonneg (by linarith)]; exact hq)
  have c : (q i / p i) ^ 2 ≤ (1 + e / d) ^ 2 := by
    rw [pq, add_div, div_self p0.ne']
    exact pow_le_pow_left₀ (by positivity) (by gcongr) 2
  have n := Fh_nonneg h q
  calc Fh S p - Fh S q ≤ ((1 + e / d) ^ 2 - 1) * Fh S q := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left b (sq1_nonneg d0 e0)

lemma step2 {x y e d η : ℝ} (r s : ℝ) (d0 : 0 < d) (dx : d ≤ x) (y0 : 0 ≤ y) (yd : y ≤ d) (e0 : 0 ≤ e) (η0 : 0 < η) (xe : x + e ≤ Real.pi) (ye : y + e ≤ Real.pi - η) :
    Fh S ![x, y, r, s] - Fh S ![x, y + e, r, s] ≤ md S d η e := by
  have a := ratio_bd h (p := ![x, y, r, s]) (q := ![x + e, y, r, s]) 0 d0 dx e0 rfl xe fun l hl => by fin_cases l; exacts [absurd rfl hl, rfl, rfl, rfl]
  have b := Fh_ex h r s y0 (yd.trans dx) e0 xe
  have c := ratio_bd h (p := ![Real.pi - x, Real.pi - y - e, r, s]) (q := ![Real.pi - x, Real.pi - y, r, s]) (e := e) 1 η0 (by change η ≤ Real.pi - y - e; linarith) e0
    (by change Real.pi - y = Real.pi - y - e + e; ring) (by change Real.pi - y ≤ Real.pi; linarith) fun l hl => by fin_cases l; exacts [rfl, absurd rfl hl, rfl, rfl]
  have f := Fh_anti h ![Real.pi - x - e, Real.pi - y, r, s] ![Real.pi - x, Real.pi - y, r, s] fun l => by
    fin_cases l
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by change 0 ≤ Real.pi - x - e; linarith) (by change Real.pi - x ≤ Real.pi; linarith) (by change Real.pi - x - e ≤ Real.pi - x; linarith)
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  unfold md; linarith

/-- An increment of one coordinate. -/
lemma step1 {p q : Fin 4 → ℝ} {d η e : ℝ} (i j : Fin 4) (d0 : 0 < d) (dj : d ≤ p j) (p0 : ∀ l, 0 ≤ p l) (e0 : 0 ≤ e) (η0 : 0 < η) (je : p j + e ≤ Real.pi) (ie : p i + e ≤ Real.pi - η)
    (hi : q i = p i + e) (ho : ∀ l, l ≠ i → p l = q l) : Fh S p - Fh S q ≤ md S d η e := by
  have n := Fh_nonneg h (ax1 η)
  have n2 := sq1_nonneg η0 e0
  rcases le_total d (p i) with k | k
  · exact (ratio_bd h i d0 k e0 hi (by rw [hi]; linarith) ho).trans (le_add_of_nonneg_right (mul_nonneg n2 n))
  by_cases ij : j = i
  · subst ij
    exact (ratio_bd h j d0 dj e0 hi (by rw [hi]; linarith) ho).trans (le_add_of_nonneg_right (mul_nonneg n2 n))
  obtain ⟨σ, s0, s1⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = j ∧ σ 1 = i := by
    have : ∀ i j : Fin 4, j ≠ i → ∃ σ : Equiv.Perm (Fin 4), σ 0 = j ∧ σ 1 = i := by decide
    exact this i j ij
  have e1 : (fun l => p (σ l)) = ![p j, p i, p (σ 2), p (σ 3)] := by ext l; fin_cases l <;> simp [s0, s1]
  have ne : ∀ l, l ≠ 1 → σ l ≠ i := fun l hl k => hl (σ.injective (k.trans s1.symm))
  have e2 : (fun l => q (σ l)) = ![p j, p i + e, p (σ 2), p (σ 3)] := by
    ext l; fin_cases l
    · simp [s0, ← ho j ij]
    · simp [s1, hi]
    · exact (ho _ (ne 2 (by decide))).symm
    · exact (ho _ (ne 3 (by decide))).symm
  rw [← Fh_perm h σ p, ← Fh_perm h σ q, e1, e2]
  exact step2 h _ _ d0 dj (p0 i) k e0 η0 je ie

omit h in
lemma md_mono (F : ∀ p, 0 ≤ Fh S p) {d η e e' : ℝ} (d0 : 0 < d) (η0 : 0 < η) (e0 : 0 ≤ e) (he : e ≤ e') : md S d η e ≤ md S d η e' := by
  have k : ∀ d : ℝ, 0 < d → (1 + e / d) ^ 2 - 1 ≤ (1 + e' / d) ^ 2 - 1 := fun d d0 => by
    have a : 0 ≤ e / d := by positivity
    have b : e / d ≤ e' / d := div_le_div_of_nonneg_right he d0.le
    nlinarith
  exact add_le_add (mul_le_mul_of_nonneg_right (k d d0) (F _)) (mul_le_mul_of_nonneg_right (k η η0) (F _))

lemma md_nonneg {d η e : ℝ} (d0 : 0 < d) (η0 : 0 < η) (e0 : 0 ≤ e) : 0 ≤ md S d η e :=
  add_nonneg (mul_nonneg (sq1_nonneg d0 e0) (Fh_nonneg h _)) (mul_nonneg (sq1_nonneg η0 e0) (Fh_nonneg h _))

/-- Increments of all coordinates. -/
lemma stepall {p q : Fin 4 → ℝ} {d η e : ℝ} (j : Fin 4) (d0 : 0 < d) (dj : d ≤ p j) (p0 : ∀ l, 0 ≤ p l) (pq : ∀ l, p l ≤ q l) (qe : ∀ l, q l ≤ p l + e) (e0 : 0 ≤ e) (η0 : 0 < η)
    (eη : e ≤ η) (hq : ∀ l, q l ≤ Real.pi - η) : Fh S p - Fh S q ≤ 4 * md S d η e := by
  have all : ∀ s : Finset (Fin 4), Fh S p - Fh S (fun l => if l ∈ s then q l else p l) ≤ #s * md S d η e := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      set u : Fin 4 → ℝ := fun l => if l ∈ s then q l else p l with hu
      have b : ∀ l, p l ≤ u l ∧ u l ≤ q l := fun l => by
        simp only [hu]; split_ifs
        · exact ⟨pq l, le_rfl⟩
        · exact ⟨le_rfl, pq l⟩
      have ui : u i = p i := by simp [hu, hi]
      have k := step1 h (p := u) (q := fun l => if l ∈ insert i s then q l else p l) (e := q i - p i) (d := d) (η := η) i j d0 (dj.trans (b j).1) (fun l => (p0 l).trans (b l).1) (by linarith [pq i]) η0
        (by linarith [(b j).2, hq j, qe i]) (by rw [ui]; linarith [hq i]) (by rw [ui]; simp) fun l hl => by simp [hu, hl]
      have m := md_mono (Fh_nonneg h) d0 η0 (by linarith [pq i]) (by linarith [qe i] : q i - p i ≤ e)
      rw [card_insert_of_notMem hi]; push_cast; linarith
  simpa using all univ

/-- **Equicontinuity away from zero.** -/
theorem Fh_mod {p q : Fin 4 → ℝ} {d η e : ℝ} (j : Fin 4) (d0 : 0 < d) (dj : d + e ≤ |p j|) (pq : ∀ l, |p l - q l| ≤ e) (η0 : 0 < η) (eη : e ≤ η) (hp : ∀ l, |p l| ≤ Real.pi - η) (hq : ∀ l, |q l| ≤ Real.pi - η) :
    |Fh S p - Fh S q| ≤ 4 * md S d η e := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans (pq 0)
  have t : ∀ l, |p l| ≤ |q l| + e ∧ |q l| ≤ |p l| + e := fun l => by
    have a := abs_sub_abs_le_abs_sub (p l) (q l)
    have b := abs_sub_abs_le_abs_sub (q l) (p l)
    rw [abs_sub_comm] at b
    constructor <;> linarith [pq l]
  have k := stepall h (p := fun l => min |p l| |q l|) (q := fun l => max |p l| |q l|) (e := e) j d0 (le_min (by linarith) (by linarith [(t j).1])) (fun l => by positivity) (fun l => min_le_max)
    (fun l => by rcases le_total |p l| |q l| with h | h <;> simp only [h, max_eq_left, max_eq_right, min_eq_left, min_eq_right] <;> linarith [(t l).1, (t l).2]) e0 η0 eη (fun l => max_le (hp l) (hq l))
  have up : ∀ r : Fin 4 → ℝ, (∀ l, min |p l| |q l| ≤ |r l|) → (∀ l, |r l| ≤ max |p l| |q l|) → Fh S (fun l => max |p l| |q l|) ≤ Fh S r ∧ Fh S r ≤ Fh S (fun l => min |p l| |q l|) := fun r h1 h2 =>
    ⟨Fh_anti h _ _ fun l => cos_abs_le (by rw [abs_of_nonneg (by positivity : 0 ≤ max |p l| |q l|)]; exact h2 l) (by rw [abs_of_nonneg (by positivity : 0 ≤ max |p l| |q l|)]; linarith [max_le (hp l) (hq l)]),
      Fh_anti h _ _ fun l => cos_abs_le (by rw [abs_of_nonneg (by positivity : 0 ≤ min |p l| |q l|)]; exact h1 l) ((h2 l).trans (by linarith [max_le (hp l) (hq l)]))⟩
  have a := up p (fun l => min_le_left _ _) fun l => le_max_left _ _
  have b := up q (fun l => min_le_right _ _) fun l => le_max_right _ _
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

end RealTime.Gap
