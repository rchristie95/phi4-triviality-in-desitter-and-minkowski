module

public import DSTriviality.ReflCur
public import DSTriviality.CritFin

/-!
# The random sets of Duminil-Copin and Panis on the lattice

For each of the eight planes `{±x_i = n}` the folded model gives a random set of sites on the side of the origin (`refl_set`).  `blk_set` states its
properties for block spins in a finite volume, for the two-point function `gV`.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DSTriviality.Flat

open Current Hankel
open Spin (Law gV ising ising_law)
open GS (blk KB KB_mk KB_diag G_blk)

/-! ### The eight planes -/

/-- The sign of a direction. -/
def sgq (q : Fin 4 × Bool) : ℤ := if q.2 then 1 else -1

lemma sgq_sq (q : Fin 4 × Bool) : sgq q = 1 ∨ sgq q = -1 := by unfold sgq; split_ifs <;> simp

/-- The distance to the plane `{±x_i = n}`, positive on the side of the origin. -/
def ht (n : ℤ) (q : Fin 4 × Bool) (x : Z4) : ℤ := n - sgq q * x q.1

/-- The reflection in this plane. -/
def rth (n : ℤ) (q : Fin 4 × Bool) : Z4 → Z4 := Spin.refl q.1 (2 * (sgq q * n))

variable {n : ℤ} {q : Fin 4 × Bool}

lemma th_th (x : Z4) : rth n q (rth n q x) = x := Spin.refl_refl _ _ _

lemma ht_th (x : Z4) : ht n q (rth n q x) = -ht n q x := by
  unfold ht rth
  rw [Spin.refl_same]
  rcases sgq_sq q with h | h <;> rw [h] <;> ring

lemma th_fix {x : Z4} (h : ht n q x = 0) : rth n q x = x := by
  ext l
  by_cases e : l = q.1
  · subst e
    unfold ht at h
    unfold rth
    rw [Spin.refl_same]
    rcases sgq_sq q with k | k <;> rw [k] at h ⊢ <;> omega
  · exact Spin.refl_other e _ _

lemma ht_nn {x y : Z4} (h : Spin.nn x y) : ht n q x ≤ ht n q y + 1 := by
  obtain ⟨j, h, r⟩ := h
  have : |x q.1 - y q.1| ≤ 1 := by
    by_cases e : q.1 = j
    · rw [e, abs_le]; omega
    · rw [r _ e]; simp
  rw [abs_le] at this
  unfold ht
  rcases sgq_sq q with k | k <;> rw [k] <;> omega

lemma nn_th {x y : Z4} : Spin.nn (rth n q x) (rth n q y) ↔ Spin.nn x y :=
  ⟨fun h => by
    have : Spin.nn (rth n q (rth n q x)) (rth n q (rth n q y)) := Spin.nn_refl q.1 (2 * (sgq q * n)) _ _ h
    rwa [th_th, th_th] at this, Spin.nn_refl _ _ _ _⟩

/-! ### From currents to correlations -/

lemma cr_G {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0) (hK : ∀ p, K s(p, p) = 0) (a b : S) :
    cr K (dl a + dl b) = ENNReal.ofReal (Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) a b) :=
  cr_ising K hK _ (f := fun φ => φ a * φ b) (by fun_prop) fun s => by rw [chi_add, chi_dl, chi_dl]

lemma GI_nonneg {S : Type*} [Fintype S] [DecidableEq S] (K : Sym2 S → ℝ≥0) (a b : S) : 0 ≤ Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) a b :=
  Spin.G_nonneg (ising_law 1) (fun _ _ => NNReal.coe_nonneg _) a b

/-- The nearest-neighbour couplings in `V`. -/
noncomputable def jn (J : ℝ≥0) (V : Finset Z4) (a b : V) : ℝ≥0 := open Classical in if Spin.nn a.1 b.1 then J else 0

lemma jn_symm (J : ℝ≥0) (V : Finset Z4) (a b : V) : jn J V a b = jn J V b a := by unfold jn; rw [Spin.nn_symm]

lemma jn_fl (J : ℝ≥0) (V : Finset Z4) : (fun a b : V => (jn J V a b : ℝ)) = fun a b : V => fl J a b := by
  ext a b; simp only [jn, fl]; split_ifs <;> simp

/-- The two-point function of the block spins in the volume `V`. -/
lemma gV_blk (t Q : ℝ≥0) (b : ℕ) (J : ℝ≥0) (V : Finset Z4) {x y : Z4} (hx : x ∈ V) (hy : y ∈ V) :
    gV (blk t Q b) (fl J) V x y = ∑ i, ∑ j, (Q : ℝ) ^ 2 * Spin.G (ising 1) (fun p q : V × Fin b => (KB t Q (jn J V) (jn_symm J V) b s(p, q) : ℝ)) (⟨x, hx⟩, i) (⟨y, hy⟩, j) := by
  rw [← G_blk]
  unfold gV
  rw [dite_eq_left ⟨hx, hy⟩, jn_fl]

/-- From extended to real numbers. -/
lemma to_real {α : Type*} {s : Finset α} {p : α → ℝ≥0∞} (hp : ∀ i, p i ≠ ∞) {f : α → ℝ} (f0 : ∀ i, 0 ≤ f i) {a c : ℝ} (a0 : 0 ≤ a) (c0 : 0 ≤ c) {e : ℝ≥0∞} (he : e ≠ ∞)
    (h : ∑ i ∈ s, p i * ENNReal.ofReal (f i) + ENNReal.ofReal a * e ≤ ENNReal.ofReal c * e) : ∑ i ∈ s, (p i).toReal * f i ≤ (c - a) * e.toReal := by
  have k1 : ∀ i ∈ s, p i * ENNReal.ofReal (f i) ≠ ∞ := fun i _ => ENNReal.mul_ne_top (hp i) ENNReal.ofReal_ne_top
  have k2 : ENNReal.ofReal a * e ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top he
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he) h
  rw [ENNReal.toReal_add (ENNReal.sum_ne_top.2 k1) k2, ENNReal.toReal_sum k1, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal a0, ENNReal.toReal_ofReal c0] at this
  have e1 : ∀ i ∈ s, (p i * ENNReal.ofReal (f i)).toReal = (p i).toReal * f i := fun i _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (f0 i)]
  rw [sum_congr rfl e1] at this
  linarith

/-- The factor for a site `y` that is not in the random set. -/
noncomputable def Fq (g : Z4 → Z4 → ℝ) (J : ℝ≥0) (n : ℤ) (q : Fin 4 × Bool) (V : Finset Z4) (y : Z4) : ℝ :=
  open Classical in if ht n q y ≤ 1 then 1 else 2 * (J * ∑ u ∈ V with Spin.nn y u, g y (rth n q u))

/-- The properties of the random set for one plane: `g` is the two-point function in `V`, `gs X` the one in `X`. -/
structure RSet (g : Z4 → Z4 → ℝ) (gs : Finset Z4 → Z4 → Z4 → ℝ) (J : ℝ≥0) (n : ℤ) (q : Fin 4 × Bool) (V W : Finset Z4) (p : Finset Z4 → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ p X
  one : ∑ X ∈ W.powerset, p X = 1
  side : ∀ X, p X ≠ 0 → ∀ x ∈ X, 0 < ht n q x
  miss : ∀ y ∈ W, 1 < ht n q y → ∑ X ∈ W.powerset with y ∉ X, p X ≤ Fq g J n q V y
  corr : ∀ o ∈ W, 0 < ht n q o → ∀ x ∈ W, 0 < ht n q x → ∀ y ∈ W, 0 ≤ ht n q y →
    ∑ X ∈ W.powerset with o ∈ X ∧ x ∈ X ∧ y ∉ X, p X * gs X o x ≤ (g o x - g o (rth n q x)) * Fq g J n q V y

section blocks
variable {t Q J : ℝ≥0} {b : ℕ} {V : Finset Z4}

lemma mir_blk (hV : ∀ x ∈ V, rth n q x ∈ V) : Mir (KB t Q (jn J V) (jn_symm J V) b) (fun p : V × Fin b => (⟨rth n q p.1, hV _ p.1.2⟩, p.2))
    {p | 0 < ht n q p.1} {p | ht n q p.1 = 0} where
  inv p := by ext1; exacts [Subtype.ext (th_th _), rfl]
  fixH p hp := by ext1; exacts [Subtype.ext (th_fix (mem_filter.1 hp).2), rfl]
  cov p := by simp only [mem_filter, mem_univ, true_and, ht_th]; omega
  dis p hp := by simp only [mem_filter, mem_univ, true_and, ht_th] at hp ⊢; omega
  LH p hp := by simp only [mem_filter, mem_univ, true_and] at hp ⊢; omega
  symm a c := by
    have e : ∀ u v : V, ((⟨rth n q u, hV _ u.2⟩ : V) = ⟨rth n q v, hV _ v.2⟩) ↔ u = v := fun u v => by
      rw [Subtype.ext_iff, Subtype.ext_iff]; exact ⟨fun h => by simpa only [th_th] using congrArg (rth n q) h, fun h => by simp only [h]⟩
    have j : jn J V ⟨rth n q a.1, hV _ a.1.2⟩ ⟨rth n q c.1, hV _ c.1.2⟩ = jn J V a.1 c.1 := by
      unfold jn; congr 1; exact propext nn_th
    simp only [KB_mk, e, j]
  cross a c ha hc := by
    simp only [mem_filter, mem_univ, true_and, ht_th] at ha hc
    have h1 : a.1 ≠ c.1 := fun h => by rw [h] at ha; omega
    have h2 : ¬ Spin.nn a.1.1 c.1.1 := fun h => by have := ht_nn (n := n) (q := q) h; omega
    simp [KB_mk, h1, jn, h2]

/-- **The random set of one plane, for block spins.** -/
theorem blk_set (hV : ∀ x ∈ V, rth n q x ∈ V) {W : Finset Z4} (hW : W ⊆ V) :
    ∃ p, RSet (gV (blk t Q b) (fl J) V) (fun X => gV (blk t Q b) (fl J) X) J n q V W p := by
  classical
  have M := mir_blk (t := t) (Q := Q) (J := J) (b := b) hV
  set K := KB t Q (jn J V) (jn_symm J V) b with hK
  set θ : V × Fin b → V × Fin b := fun p => (⟨rth n q p.1, hV _ p.1.2⟩, p.2) with hθ
  set L : Finset (V × Fin b) := {p | 0 < ht n q p.1} with hL
  set H : Finset (V × Fin b) := {p | ht n q p.1 = 0} with hH
  have Kd : ∀ p, K s(p, p) = 0 := KB_diag
  have Id : ∀ (A : Finset (V × Fin b)) p, Kin K A s(p, p) = 0 := fun A p => by unfold Kin; split_ifs; exacts [Kd p, rfl]
  obtain ⟨p, p1, -, p3, p4, p5⟩ := refl_set M
  set GI := Spin.G (ising 1) (fun p q => (K s(p, q) : ℝ)) with hGI
  have G0 : ∀ a c, 0 ≤ GI a c := GI_nonneg K
  simp only [cr_G K Kd, cr_G _ (Id _)] at p4 p5
  have pt : ∀ X, p X ≠ ∞ := fun X => ne_top_of_le_ne_top ENNReal.one_ne_top ((single_le_sum (fun _ _ => zero_le) (mem_univ X)).trans_eq p1)
  set g := gV (blk t Q b) (fl J) V with hg
  -- the bound for a block
  let Bk : Z4 → Finset (V × Fin b) := fun y => univ.filter fun r => r.1.1 = y
  have mB : ∀ y r, r ∈ Bk y ↔ r.1.1 = y := fun y r => by simp [Bk]
  have EF : ∀ (y : Z4) (hy : y ∈ V), 1 < ht n q y → Eh K θ L (Bk y) ≤ ENNReal.ofReal (Fq g J n q V y) := fun y hy h1 => by
    unfold Eh Fq
    rw [ite_eq_right (not_le.2 h1), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    refine mul_le_mul_right ?_ _
    have e1 : ∀ v ∈ Bk y, ∀ u ∈ L \ (Bk y), (K s(v, u) : ℝ≥0∞) * cr K (dl v + dl (θ u))
        = ENNReal.ofReal ((jn J V v.1 u.1 : ℝ) * (Q ^ 2 * GI v (θ u))) := fun v hv u hu => by
      have ne : v.1 ≠ u.1 := fun h => (mem_sdiff.1 hu).2 (by
        rw [mB] at hv ⊢; rw [← h]; exact hv)
      rw [cr_G K Kd, hK, KB_mk, ite_eq_right fun h => ne h.1, ite_eq_right ne, zero_add, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul, mul_assoc]
      congr 2
      rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
    rw [sum_congr rfl fun v hv => sum_congr rfl fun u hu => e1 v hv u hu]
    have nn0 : ∀ v u, 0 ≤ (jn J V v.1 u.1 : ℝ) * (Q ^ 2 * GI v (θ u)) := fun v u => mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (by positivity) (G0 _ _))
    rw [sum_congr rfl fun v _ => (ENNReal.ofReal_sum_of_nonneg fun u _ => nn0 v u).symm, ← ENNReal.ofReal_sum_of_nonneg fun v _ => sum_nonneg fun u _ => nn0 v u]
    refine ENNReal.ofReal_le_ofReal ?_
    have s1 : ∑ v ∈ Bk y, ∑ u ∈ L \ (Bk y), (jn J V v.1 u.1 : ℝ) * (Q ^ 2 * GI v (θ u))
        ≤ ∑ v ∈ Bk y, ∑ u, (jn J V v.1 u.1 : ℝ) * (Q ^ 2 * GI v (θ u)) :=
      sum_le_sum fun v _ => sum_le_univ_sum_of_nonneg fun u => nn0 v u
    refine s1.trans (le_of_eq ?_)
    have bl : Bk y = ({⟨y, hy⟩} : Finset V) ×ˢ univ := by
      ext r; rw [mB, mem_product, mem_singleton]; simp only [mem_univ, and_true]; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [bl, sum_product, sum_singleton]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm, sum_filter, ← sum_coe_sort V, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    by_cases k : Spin.nn y u
    · rw [ite_eq_left k, hg, gV_blk t Q b J V hy (hV _ u.2), mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by simp only [jn, k, ite_true]; rfl
    · simp [jn, k]
  have BL : ∀ y : Z4, 1 < ht n q y → Bk y ⊆ L ∧ ∀ v ∈ Bk y, ∀ h ∈ H, K s(v, h) = 0 := fun y h1 => by
    refine ⟨fun r hr => ?_, fun v hv h hh => ?_⟩
    · rw [mB] at hr; simp only [hL, mem_filter, mem_univ, true_and]; rw [hr]; omega
    · rw [mB] at hv; simp only [hH, mem_filter, mem_univ, true_and] at hh
      have a : v.1 ≠ h.1 := fun e => by rw [← e, hv] at hh; omega
      have c : ¬ Spin.nn v.1.1 h.1.1 := fun e => by have := ht_nn (n := n) (q := q) e; rw [hv] at this; omega
      simp [hK, KB_mk, a, jn, c]
  -- the blocks inside `X`
  let pi : Finset (V × Fin b) → Finset Z4 := fun X => W.filter fun u => 0 < ht n q u ∧ ∀ (h : u ∈ V) (i : Fin b), ((⟨u, h⟩ : V), i) ∈ X
  have mpi : ∀ X, pi X ∈ W.powerset := fun X => mem_powerset.2 (filter_subset _ _)
  let P : Finset Z4 → ℝ := fun Y => ∑ X with pi X = Y, (p X).toReal
  have push : ∀ (C : Finset Z4 → Prop) [DecidablePred C] (f : Finset Z4 → ℝ), ∑ Y ∈ W.powerset with C Y, P Y * f Y = ∑ X with C (pi X), (p X).toReal * f (pi X) := fun C _ f => by
    rw [sum_filter, sum_filter, ← sum_fiberwise_of_maps_to (s := univ) (t := W.powerset) (g := pi) fun X _ => mpi X]
    refine sum_congr rfl fun Y _ => ?_
    by_cases c : C Y
    · rw [ite_eq_left c, sum_mul]
      exact sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2, ite_eq_left c]
    · rw [ite_eq_right c]
      exact (sum_eq_zero fun X hX => by rw [(mem_filter.1 hX).2, ite_eq_right c]).symm
  have nsub : ∀ {y : Z4}, y ∈ W → 0 < ht n q y → ∀ X, y ∉ pi X → ¬ Bk y ⊆ X := fun {y} hy h1 X hX hs =>
    hX (mem_filter.2 ⟨hy, h1, fun h i => hs ((mB _ _).2 rfl)⟩)
  refine ⟨P, fun Y => sum_nonneg fun _ _ => ENNReal.toReal_nonneg, ?_, fun Y hY x hx => ?_, fun y hy h1 => ?_, fun o ho ho1 x hx hx1 y hy hy0 => ?_⟩
  · have := push (fun _ => True) fun _ => 1
    simp only [mul_one, filter_true] at this
    rw [this, ← ENNReal.toReal_sum fun X _ => pt X, p1, ENNReal.toReal_one]
  · obtain ⟨X, hX, -⟩ := exists_ne_zero_of_sum_ne_zero hY
    rw [← (mem_filter.1 hX).2] at hx
    exact (mem_filter.1 hx).2.1
  · have := push (fun Y => y ∉ Y) fun _ => 1
    simp only [mul_one] at this
    rw [this, ← ENNReal.toReal_sum fun X _ => pt X]
    refine ENNReal.toReal_le_of_le_ofReal ?_ (le_trans ?_ (EF y (hW hy) h1))
    · unfold Fq; rw [ite_eq_right (not_le.2 h1)]
      exact mul_nonneg zero_le_two (mul_nonneg (NNReal.coe_nonneg _) (sum_nonneg fun u hu => by
        rw [hg, gV_blk t Q b J V (hW hy) (hV _ (mem_filter.1 hu).1)]
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (G0 _ _)))
    · refine le_trans ?_ (p3 _ (BL y h1).1 (BL y h1).2)
      exact sum_le_sum_of_subset fun X hX => mem_filter.2 ⟨mem_univ _, nsub hy (by omega) X (mem_filter.1 hX).2⟩
  · rw [push]
    -- the correlations inside `X`
    have ins : ∀ X, o ∈ pi X → x ∈ pi X → gV (blk t Q b) (fl J) (pi X) o x
        ≤ ∑ i, ∑ j, (Q : ℝ) ^ 2 * Spin.G (ising 1) (fun p q => (Kin K (X ∩ L) s(p, q) : ℝ)) (⟨o, hW ho⟩, i) (⟨x, hW hx⟩, j) := fun X h1 h2 => by
      rw [gV_blk t Q b J (pi X) h1 h2]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      have sV : pi X ⊆ V := (filter_subset _ _).trans hW
      let e : (pi X) × Fin b ↪ V × Fin b := ⟨fun r => (⟨r.1, sV r.1.2⟩, r.2), fun r s h => by
        have h1 := (Prod.ext_iff.1 h).1; have h2 := (Prod.ext_iff.1 h).2
        exact Prod.ext (Subtype.ext (by simpa using h1)) h2⟩
      have em : ∀ r, e r ∈ X ∩ L := fun r => by
        obtain ⟨_, h3, h4⟩ := mem_filter.1 r.1.2
        exact mem_inter.2 ⟨h4 _ _, mem_filter.2 ⟨mem_univ _, h3⟩⟩
      have k := Spin.G_embed (ising_law 1) e (K := fun p q => (Kin K (X ∩ L) s(p, q) : ℝ)) (fun _ _ => NNReal.coe_nonneg _) (⟨o, h1⟩, i) (⟨x, h2⟩, j)
      refine (le_of_eq ?_).trans k
      congr 1
      ext r s
      have : Kin K (X ∩ L) s(e r, e s) = K s(e r, e s) := ite_eq_left ((mem_ins _).2 ⟨em r, em s⟩)
      have q1 : ((e r).1 = (e s).1) = (r.1 = s.1) := propext
        ⟨fun h => by have k := congrArg Subtype.val h; exact Subtype.ext k, fun h => by have k := congrArg Subtype.val h; exact Subtype.ext k⟩
      have q2 : ((e r).2 = (e s).2) = (r.2 = s.2) := rfl
      have q3 : jn J V (e r).1 (e s).1 = jn J (pi X) r.1 s.1 := rfl
      rw [this, hK, KB_mk, KB_mk]
      simp only [q1, q2, q3]
    set oi : Fin b → V × Fin b := fun i => (⟨o, hW ho⟩, i) with hoi
    set xj : Fin b → V × Fin b := fun j => (⟨x, hW hx⟩, j) with hxj
    have oL : ∀ i, oi i ∈ L := fun i => mem_filter.2 ⟨mem_univ _, ho1⟩
    have xL : ∀ j, xj j ∈ L := fun j => mem_filter.2 ⟨mem_univ _, hx1⟩
    have Kn : ∀ X a c, 0 ≤ Spin.G (ising 1) (fun p q => (Kin K (X ∩ L) s(p, q) : ℝ)) a c := fun X => GI_nonneg _
    have A1 : ∀ i j, ∑ X with oi i ∈ X ∧ xj j ∈ X, (p X).toReal * Spin.G (ising 1) (fun p q => (Kin K (X ∩ L) s(p, q) : ℝ)) (oi i) (xj j) ≤ GI (oi i) (xj j) - GI (oi i) (θ (xj j)) := fun i j => by
      have := to_real (s := ({X | oi i ∈ X ∧ xj j ∈ X} : Finset (Finset (V × Fin b)))) pt (fun X => Kn X (oi i) (xj j)) (G0 (oi i) (θ (xj j))) (G0 (oi i) (xj j)) ENNReal.one_ne_top (by
        rw [mul_one, mul_one]; exact p4 _ (oL i) _ (xL j))
      simpa using this
    have A2 : ∀ i j, ∑ X with oi i ∈ X ∧ xj j ∈ X ∧ y ∉ pi X, (p X).toReal * Spin.G (ising 1) (fun p q => (Kin K (X ∩ L) s(p, q) : ℝ)) (oi i) (xj j)
        ≤ (GI (oi i) (xj j) - GI (oi i) (θ (xj j))) * Fq g J n q V y := fun i j => by
      have D0 : 0 ≤ GI (oi i) (xj j) - GI (oi i) (θ (xj j)) := (sum_nonneg fun X _ => mul_nonneg ENNReal.toReal_nonneg (Kn X _ _)).trans (A1 i j)
      by_cases h1 : ht n q y ≤ 1
      · unfold Fq
        rw [ite_eq_left h1, mul_one]
        refine le_trans (sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ => mul_nonneg ENNReal.toReal_nonneg (Kn X _ _)) (A1 i j)
        obtain ⟨-, a, c, -⟩ := mem_filter.1 hX
        exact mem_filter.2 ⟨mem_univ _, a, c⟩
      · replace h1 := not_le.1 h1
        have E1 := EF y (hW hy) h1
        have et := ne_top_of_le_ne_top ENNReal.ofReal_ne_top E1
        have F0 : 0 ≤ Fq g J n q V y := by
          unfold Fq; rw [ite_eq_right (not_le.2 h1)]
          exact mul_nonneg zero_le_two (mul_nonneg (NNReal.coe_nonneg _) (sum_nonneg fun u hu => by
            rw [hg, gV_blk t Q b J V (hW hy) (hV _ (mem_filter.1 hu).1)]
            exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (G0 _ _)))
        have := to_real pt (fun X => Kn X (oi i) (xj j)) (G0 (oi i) (θ (xj j))) (G0 (oi i) (xj j)) et (p5 _ (oL i) _ (xL j) _ (BL y h1).1 (BL y h1).2)
        refine le_trans (sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ => mul_nonneg ENNReal.toReal_nonneg (Kn X _ _))
          (this.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal F0 E1) D0))
        obtain ⟨-, a, c, d⟩ := mem_filter.1 hX
        exact mem_filter.2 ⟨mem_univ _, a, c, nsub hy (by omega) X d⟩
    calc _ ≤ ∑ X with o ∈ pi X ∧ x ∈ pi X ∧ y ∉ pi X, (p X).toReal * ∑ i, ∑ j, (Q : ℝ) ^ 2 * Spin.G (ising 1) (fun p q => (Kin K (X ∩ L) s(p, q) : ℝ)) (oi i) (xj j) :=
          sum_le_sum fun X hX => mul_le_mul_of_nonneg_left (ins X (mem_filter.1 hX).2.1 (mem_filter.1 hX).2.2.1) ENNReal.toReal_nonneg
      _ = ∑ i, ∑ j, (Q : ℝ) ^ 2 * ∑ X with o ∈ pi X ∧ x ∈ pi X ∧ y ∉ pi X, (p X).toReal * Spin.G (ising 1) (fun p q => (Kin K (X ∩ L) s(p, q) : ℝ)) (oi i) (xj j) := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun X _ => by ring
      _ ≤ ∑ i, ∑ j, (Q : ℝ) ^ 2 * ((GI (oi i) (xj j) - GI (oi i) (θ (xj j))) * Fq g J n q V y) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_trans ?_ (A2 i j)) (by positivity)
          refine sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ => mul_nonneg ENNReal.toReal_nonneg (Kn X _ _)
          obtain ⟨-, a, c, d⟩ := mem_filter.1 hX
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2.2 _ _, (mem_filter.1 c).2.2 _ _, d⟩
      _ = _ := by
          rw [hg, gV_blk t Q b J V (hW ho) (hW hx), gV_blk t Q b J V (hW ho) (hV _ (hW hx)), ← sum_sub_distrib, sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_sub_distrib, sum_mul]
          exact sum_congr rfl fun j _ => by ring

end blocks

/-! ### All planes together -/

section comb
variable {V : Fin 4 × Bool → Finset Z4} {W : Finset Z4} {g : Fin 4 × Bool → Z4 → Z4 → ℝ} {gs : Finset Z4 → Z4 → Z4 → ℝ} {J : ℝ≥0}
  {p : Fin 4 × Bool → Finset Z4 → ℝ}

/-- The product measure and one of its factors. -/
lemma prod_one (h1 : ∀ q, ∑ X ∈ W.powerset, p q X = 1) (q : Fin 4 × Bool) (f : Finset Z4 → ℝ) :
    ∑ X ∈ Fintype.piFinset fun _ : Fin 4 × Bool => W.powerset, (∏ r, p r (X r)) * f (X q) = ∑ X ∈ W.powerset, p q X * f X := by
  have := prod_univ_sum (fun _ : Fin 4 × Bool => W.powerset) fun r X => p r X * if r = q then f X else 1
  have e1 : ∀ r, ∑ X ∈ W.powerset, p r X * (if r = q then f X else 1) = if r = q then ∑ X ∈ W.powerset, p q X * f X else 1 := fun r => by
    split_ifs with h
    · rw [h]
    · simp only [mul_one, h1]
  simp only [e1, prod_ite_eq', mem_univ, ite_true, prod_mul_distrib] at this
  exact this.symm

open scoped Classical in
/-- **The inequality of Duminil-Copin and Panis**, in finite volume. -/
theorem dcp_fin (hn : 2 ≤ n) (R : ∀ q, RSet (g q) gs J n q (V q) W (p q)) (hW : ∀ x : Z4, x ∈ W ↔ ∀ q, 0 ≤ ht n q x)
    (gs0 : ∀ X x y, 0 ≤ gs X x y) (gsm : ∀ X Y : Finset Z4, X ⊆ Y → ∀ x y, gs X x y ≤ gs Y x y) (Fn : ∀ q y, 0 ≤ Fq (g q) J n q (V q) y) {c : ℝ}
    (hc : ∀ S : Finset Z4, (0 : Z4) ∈ S → S ⊆ W → (∀ x ∈ S, ∀ q, 0 < ht n q x) → c ≤ J * ∑ x ∈ S, ∑ y ∈ W \ S, if Spin.nn x y then gs S 0 x else 0) (c0 : 0 ≤ c) :
    c * (1 - ∑ q, Fq (g q) J n q (V q) 0)
      ≤ ∑ q, J * ∑ x ∈ W with 0 < ht n q x, ∑ y ∈ W, if Spin.nn x y then (g q 0 x - g q 0 (rth n q x)) * Fq (g q) J n q (V q) y else 0 := by
  classical
  have h0 : ∀ q, ht n q 0 = n := fun q => by simp [ht]
  have oW : (0 : Z4) ∈ W := (hW 0).2 fun q => by rw [h0]; omega
  set Ω := Fintype.piFinset fun _ : Fin 4 × Bool => W.powerset with hΩ
  set P : ((Fin 4 × Bool) → Finset Z4) → ℝ := fun X => ∏ r, p r (X r) with hP
  have P0 : ∀ X, 0 ≤ P X := fun X => prod_nonneg fun r _ => (R r).nonneg _
  have one : ∀ q, ∑ X ∈ W.powerset, p q X = 1 := fun q => (R q).one
  have mar := fun q f => prod_one one q f
  let S : ((Fin 4 × Bool) → Finset Z4) → Finset Z4 := fun X => W.filter fun x => ∀ q, x ∈ X q
  have SX : ∀ X q, S X ⊆ X q := fun X q x hx => (mem_filter.1 hx).2 q
  -- the site 0 is in all sets, except for a small probability
  have low : 1 - ∑ q, Fq (g q) J n q (V q) 0 ≤ ∑ X ∈ Ω with 0 ∈ S X, P X := by
    have t : ∑ X ∈ Ω, P X = 1 := by simpa [one] using mar (0, true) fun _ => 1
    have t2 := sum_filter_add_sum_filter_not Ω (fun X => 0 ∈ S X) P
    have t3 : ∑ X ∈ Ω with ¬ 0 ∈ S X, P X ≤ ∑ q, Fq (g q) J n q (V q) 0 := by
      calc _ ≤ ∑ X ∈ Ω with ¬ 0 ∈ S X, ∑ q, P X * (if (0 : Z4) ∉ X q then 1 else 0) := sum_le_sum fun X hX => by
            have : ∃ q, (0 : Z4) ∉ X q := by
              by_contra h; push Not at h
              exact (mem_filter.1 hX).2 (mem_filter.2 ⟨oW, h⟩)
            obtain ⟨q, hq⟩ := this
            refine le_trans ?_ (single_le_sum (f := fun q => P X * (if (0 : Z4) ∉ X q then 1 else 0)) (fun r _ => mul_nonneg (P0 X) (by split_ifs <;> simp)) (mem_univ q))
            rw [ite_eq_left hq, mul_one]
        _ ≤ ∑ X ∈ Ω, ∑ q, P X * (if (0 : Z4) ∉ X q then 1 else 0) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X _ _ => sum_nonneg fun q _ => mul_nonneg (P0 X) (by split_ifs <;> simp)
        _ = ∑ q, ∑ X ∈ W.powerset, p q X * (if (0 : Z4) ∉ X then 1 else 0) := by
            rw [sum_comm]; exact sum_congr rfl fun q _ => mar q fun X => if (0 : Z4) ∉ X then 1 else 0
        _ ≤ _ := sum_le_sum fun q _ => by
            simp only [mul_ite, mul_one, mul_zero]
            rw [← sum_filter]
            exact (R q).miss 0 oW (by rw [h0]; omega)
    linarith
  -- a boundary edge of the intersection is a boundary edge of one of the sets
  have key : ∀ X ∈ Ω, 0 ∈ S X → P X * c ≤ ∑ q, J * ∑ x ∈ W with 0 < ht n q x, ∑ y ∈ W, if Spin.nn x y then P X * (if (0 : Z4) ∈ X q ∧ x ∈ X q ∧ y ∉ X q then gs (X q) 0 x else 0) else 0 := fun X hX h => by
    have T0 : ∀ q x y, 0 ≤ if Spin.nn x y then P X * (if (0 : Z4) ∈ X q ∧ x ∈ X q ∧ y ∉ X q then gs (X q) 0 x else 0) else 0 := fun q x y => by
      split_ifs
      · exact mul_nonneg (P0 X) (gs0 _ _ _)
      · simp
      · exact le_rfl
    by_cases PX : P X = 0
    · rw [PX, zero_mul]
      exact sum_nonneg fun q _ => mul_nonneg J.2 (sum_nonneg fun x _ => sum_nonneg fun y _ => by simp [PX])
    have pq : ∀ q, p q (X q) ≠ 0 := fun q hq => PX (prod_eq_zero (mem_univ q) hq)
    refine (mul_le_mul_of_nonneg_left (hc (S X) h (filter_subset _ _) fun x hx q => (R q).side _ (pq q) x (SX X q hx)) (P0 X)).trans ?_
    rw [← mul_sum, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ J.2
    have st : ∀ x ∈ S X, ∀ y ∈ W \ S X, P X * (if Spin.nn x y then gs (S X) 0 x else 0)
        ≤ ∑ q, if 0 < ht n q x then (if Spin.nn x y then P X * (if (0 : Z4) ∈ X q ∧ x ∈ X q ∧ y ∉ X q then gs (X q) 0 x else 0) else 0) else 0 := fun x hx y hy => by
      obtain ⟨yW, yS⟩ := mem_sdiff.1 hy
      have : ∃ q, y ∉ X q := by
        by_contra k; push Not at k
        exact yS (mem_filter.2 ⟨yW, k⟩)
      obtain ⟨q, hq⟩ := this
      refine le_trans ?_ (single_le_sum (f := fun q => if 0 < ht n q x then (if Spin.nn x y then P X * (if (0 : Z4) ∈ X q ∧ x ∈ X q ∧ y ∉ X q then gs (X q) 0 x else 0) else 0) else 0)
        (fun r _ => by beta_reduce; split_ifs with k1 k2 k3; exacts [mul_nonneg (P0 X) (gs0 _ _ _), by simp, le_rfl, le_rfl]) (mem_univ q))
      beta_reduce
      have hx' : 0 < ht n q x := (R q).side _ (pq q) x (SX X q hx)
      rw [ite_eq_left hx', ite_eq_left (show (0 : Z4) ∈ X q ∧ x ∈ X q ∧ y ∉ X q from ⟨SX X q h, SX X q hx, hq⟩)]
      split_ifs
      · exact mul_le_mul_of_nonneg_left (gsm _ _ (SX X q) _ _) (P0 X)
      · simp
    have T1 : ∀ q x y, 0 ≤ if 0 < ht n q x then (if Spin.nn x y then P X * (if (0 : Z4) ∈ X q ∧ x ∈ X q ∧ y ∉ X q then gs (X q) 0 x else 0) else 0) else 0 := fun q x y => by
      by_cases k : 0 < ht n q x
      · rw [ite_eq_left k]; exact T0 q x y
      · rw [ite_eq_right k]
    calc _ = ∑ x ∈ S X, ∑ y ∈ W \ S X, P X * (if Spin.nn x y then gs (S X) 0 x else 0) := by simp only [mul_sum]
      _ ≤ ∑ x ∈ S X, ∑ y ∈ W \ S X, ∑ q, _ := sum_le_sum fun x hx => sum_le_sum fun y hy => st x hx y hy
      _ ≤ ∑ x ∈ W, ∑ y ∈ W, ∑ q, _ := by
          refine (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg sdiff_subset fun y _ _ => sum_nonneg fun q _ => T1 q x y).trans ?_
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => sum_nonneg fun y _ => sum_nonneg fun q _ => T1 q x y
      _ = _ := by
          simp only [sum_comm (s := W) (t := (univ : Finset (Fin 4 × Bool)))]
          refine sum_congr rfl fun q _ => ?_
          rw [sum_filter]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
  calc _ ≤ c * ∑ X ∈ Ω with 0 ∈ S X, P X := mul_le_mul_of_nonneg_left low c0
    _ = ∑ X ∈ Ω with 0 ∈ S X, P X * c := by rw [mul_comm, sum_mul]
    _ ≤ ∑ X ∈ Ω with 0 ∈ S X, _ := sum_le_sum fun X hX => key X (mem_filter.1 hX).1 (mem_filter.1 hX).2
    _ ≤ ∑ X ∈ Ω, _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X _ _ => sum_nonneg fun q _ => mul_nonneg J.2 (sum_nonneg fun x _ => sum_nonneg fun y _ => by
        split_ifs
        · exact mul_nonneg (P0 X) (gs0 _ _ _)
        · simp
        · exact le_rfl)
    _ = ∑ q, J * ∑ x ∈ W with 0 < ht n q x, ∑ y ∈ W, if Spin.nn x y then ∑ X ∈ W.powerset, p q X * (if (0 : Z4) ∈ X ∧ x ∈ X ∧ y ∉ X then gs X 0 x else 0) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        split_ifs
        · exact mar q fun X => if (0 : Z4) ∈ X ∧ x ∈ X ∧ y ∉ X then gs X 0 x else 0
        · simp
    _ ≤ _ := by
        refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => sum_le_sum fun y hy => ?_) J.2
        split_ifs
        · simp only [mul_ite, mul_zero]
          rw [← sum_filter]
          exact (R q).corr 0 oW (by rw [h0]; omega) x (mem_filter.1 hx).1 (mem_filter.1 hx).2 y hy ((hW y).1 hy q)
        · exact le_rfl

end comb

/-! ### The laws for which the inequality holds -/

open scoped Classical in
/-- The inequality of Duminil-Copin and Panis for the single-spin law `ρ`. -/
def DCPLaw (ρ : Measure ℝ) : Prop := ∀ (n : ℤ) (_ : 2 ≤ n) (J : ℝ≥0) (W : Finset Z4) (_ : ∀ x : Z4, x ∈ W ↔ ∀ q, 0 ≤ ht n q x) (V : Fin 4 × Bool → Finset Z4)
  (_ : ∀ q, ∀ x ∈ V q, rth n q x ∈ V q) (_ : ∀ q, W ⊆ V q) (c : ℝ) (_ : 0 ≤ c)
  (_ : ∀ S : Finset Z4, (0 : Z4) ∈ S → S ⊆ W → (∀ x ∈ S, ∀ q, 0 < ht n q x) → c < J * ∑ x ∈ S, ∑ y ∈ W \ S, if Spin.nn x y then gV ρ (fl J) S 0 x else 0),
  c * (1 - ∑ q, Fq (gV ρ (fl J) (V q)) J n q (V q) 0)
    ≤ ∑ q, J * ∑ x ∈ W with 0 < ht n q x, ∑ y ∈ W, if Spin.nn x y then (gV ρ (fl J) (V q) 0 x - gV ρ (fl J) (V q) 0 (rth n q x)) * Fq (gV ρ (fl J) (V q)) J n q (V q) y else 0

section laws
variable {t Q J : ℝ≥0} {b : ℕ}

lemma blk_nonneg (V : Finset Z4) (x y : Z4) : 0 ≤ gV (blk t Q b) (fl J) V x y := by
  by_cases h : x ∈ V ∧ y ∈ V
  · rw [gV_blk t Q b J V h.1 h.2]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (GI_nonneg _ _ _)
  · unfold gV; rw [dite_eq_right h]

lemma blk_mono {X Y : Finset Z4} (h : X ⊆ Y) (x y : Z4) : gV (blk t Q b) (fl J) X x y ≤ gV (blk t Q b) (fl J) Y x y := by
  by_cases k : x ∈ X ∧ y ∈ X
  · rw [gV_blk t Q b J X k.1 k.2, gV_blk t Q b J Y (h k.1) (h k.2)]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    let e : X × Fin b ↪ Y × Fin b := ⟨fun r => (⟨r.1, h r.1.2⟩, r.2), fun r s h => by
      have h1 := (Prod.ext_iff.1 h).1; have h2 := (Prod.ext_iff.1 h).2
      exact Prod.ext (Subtype.ext (by simpa using h1)) h2⟩
    refine (le_of_eq ?_).trans (Spin.G_embed (ising_law 1) e (K := fun p q => (KB t Q (jn J Y) (jn_symm J Y) b s(p, q) : ℝ)) (fun _ _ => NNReal.coe_nonneg _) (⟨x, k.1⟩, i) (⟨y, k.2⟩, j))
    congr 1
    ext r s
    have q1 : ((e r).1 = (e s).1) = (r.1 = s.1) := propext
      ⟨fun h => by have k := congrArg Subtype.val h; exact Subtype.ext k, fun h => by have k := congrArg Subtype.val h; exact Subtype.ext k⟩
    have q2 : ((e r).2 = (e s).2) = (r.2 = s.2) := rfl
    have q3 : jn J Y (e r).1 (e s).1 = jn J X r.1 s.1 := rfl
    rw [KB_mk, KB_mk]
    simp only [q1, q2, q3]
  · conv_lhs => unfold gV
    rw [dite_eq_right k]; exact blk_nonneg _ _ _

lemma Fq_nonneg {g : Z4 → Z4 → ℝ} (h : ∀ x y, 0 ≤ g x y) (V : Finset Z4) (y : Z4) : 0 ≤ Fq g J n q V y := by
  unfold Fq
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg zero_le_two (mul_nonneg J.2 (sum_nonneg fun u _ => h _ _))

variable (t Q b) in
theorem dcp_blk : DCPLaw (blk t Q b) := fun n hn J W hW V hV WV c c0 hc => by
  choose p hp using fun q => blk_set (t := t) (Q := Q) (J := J) (b := b) (hV q) (WV q)
  exact dcp_fin hn hp hW blk_nonneg (fun X Y h => blk_mono h) (fun q y => Fq_nonneg (blk_nonneg _) _ _) (fun S h1 h2 h3 => (hc S h1 h2 h3).le) c0

/-- The inequality passes to limits of laws. -/
lemma dcp_lim {ρ : ℕ → Measure ℝ} {ν : Measure ℝ} (h : ∀ᶠ k in atTop, DCPLaw (ρ k))
    (l : ∀ (J : ℝ≥0) (V : Finset Z4) x y, Tendsto (fun k => gV (ρ k) (fl J) V x y) atTop (𝓝 (gV ν (fl J) V x y))) : DCPLaw ν := fun n hn J W hW V hV WV c c0 hc => by
  classical
  have F : ∀ q y, Tendsto (fun k => Fq (gV (ρ k) (fl J) (V q)) J n q (V q) y) atTop (𝓝 (Fq (gV ν (fl J) (V q)) J n q (V q) y)) := fun q y => by
    unfold Fq
    split_ifs
    · exact tendsto_const_nhds
    · exact ((tendsto_finsetSum _ fun u _ => l _ _ _ _).const_mul _).const_mul _
  have ev : ∀ᶠ k in atTop, ∀ S ∈ W.powerset, (0 : Z4) ∈ S → (∀ x ∈ S, ∀ q, 0 < ht n q x) → c < J * ∑ x ∈ S, ∑ y ∈ W \ S, if Spin.nn x y then gV (ρ k) (fl J) S 0 x else 0 := by
    refine (eventually_all_finset _).2 fun S hS => ?_
    by_cases k : (0 : Z4) ∈ S ∧ ∀ x ∈ S, ∀ q, 0 < ht n q x
    · have T : Tendsto (fun k => J * ∑ x ∈ S, ∑ y ∈ W \ S, if Spin.nn x y then gV (ρ k) (fl J) S 0 x else 0) atTop
          (𝓝 (J * ∑ x ∈ S, ∑ y ∈ W \ S, if Spin.nn x y then gV ν (fl J) S 0 x else 0)) := by
        refine (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ?_).const_mul _
        split_ifs
        · exact l _ _ _ _
        · exact tendsto_const_nhds
      filter_upwards [T.eventually_const_lt (hc S k.1 (mem_powerset.1 hS) k.2)] with k hk _ _ using hk
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ k
  have T : ∀ q x y, Tendsto (fun k => if Spin.nn x y then (gV (ρ k) (fl J) (V q) 0 x - gV (ρ k) (fl J) (V q) 0 (rth n q x)) * Fq (gV (ρ k) (fl J) (V q)) J n q (V q) y else 0) atTop
      (𝓝 (if Spin.nn x y then (gV ν (fl J) (V q) 0 x - gV ν (fl J) (V q) 0 (rth n q x)) * Fq (gV ν (fl J) (V q)) J n q (V q) y else 0)) := fun q x y => by
    split_ifs
    · exact ((l _ _ _ _).sub (l _ _ _ _)).mul (F q y)
    · exact tendsto_const_nhds
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (tendsto_finsetSum _ fun q _ => F q 0)).const_mul c)
    (tendsto_finsetSum _ fun q _ => (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => T q x y).const_mul _) ?_
  · filter_upwards [h, ev] with k h1 h2
    exact h1 n hn J W hW V hV WV c c0 fun S a1 a2 a3 => h2 S (mem_powerset.2 a2) a1 a3

/-- **The inequality for `φ⁴`.** -/
theorem dcp_phi {l : ℝ} (hl : 0 < l) (mu : ℝ) : DCPLaw (GS.nphi l mu) := by
  refine dcp_lim (ρ := GS.bl l mu) ?_ fun J V x y => ?_
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (GS.den_pos (mu * GS.al l ^ 2))
    filter_upwards [eventually_ge_atTop N] with k hk
    have hp := hN k hk
    exact dcp_blk ⟨GS.th (mu * GS.al l ^ 2) k, one_div_nonneg.2 hp.2.le⟩ ⟨GS.al l / GS.be k ^ 3, div_nonneg (GS.al_pos hl).le (pow_pos hp.1 _).le⟩ k
  · unfold gV
    split_ifs
    · exact GS.ev_lim hl _ (by fun_prop) ((Spin.tm_coord _).mul (Spin.tm_coord _))
    · exact tendsto_const_nhds

/-- **The inequality for Ising spins.** -/
theorem dcp_ising : DCPLaw (ising 1) := by
  have h : ∀ (J : ℝ≥0) (V : Finset Z4) x y, gV (blk (0 : ℝ≥0) (1 : ℝ≥0) 1) (fl J) V x y = gV (ising 1) (fl J) V x y := fun J V x y => by
    by_cases k : x ∈ V ∧ y ∈ V
    · rw [gV_blk 0 1 1 J V k.1 k.2]
      simp only [univ_unique, sum_singleton, NNReal.coe_one, one_pow, one_mul]
      unfold gV
      rw [dite_eq_left k]
      have := Spin.ev_equiv (ising_law 1) (Equiv.prodUnique V (Fin 1)) (fun a b : V => fl J a b) fun φ => φ (⟨x, k.1⟩, default) * φ (⟨y, k.2⟩, default)
      refine Eq.trans ?_ this.symm
      unfold Spin.G
      congr 1
      ext r s
      have e : r.2 = s.2 := Subsingleton.elim _ _
      have j := congrFun (congrFun (jn_fl J V) r.1) s.1
      rw [KB_mk]
      simp only [e, and_true, NNReal.coe_zero]
      split_ifs with d
      · have : jn J V r.1 s.1 = 0 := by rw [d]; exact ite_eq_right Spin.nn_ne
        rw [this] at j; exact j
      · simp only [zero_add, one_pow, mul_one]; exact j
    · unfold gV; rw [dite_eq_right k, dite_eq_right k]
  refine dcp_lim (ρ := fun _ => blk (0 : ℝ≥0) (1 : ℝ≥0) 1) (Eventually.of_forall fun _ => dcp_blk 0 1 1) fun J V x y => ?_
  simp only [h]; exact tendsto_const_nhds

end laws

end DSTriviality.Flat
