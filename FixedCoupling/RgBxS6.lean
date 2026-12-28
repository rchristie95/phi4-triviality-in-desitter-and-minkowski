import FixedCoupling.RgBxS5
/-!
# Package B-b, part 6: comparison of the finite systems from bounds of the errors

`bxS_Err` : the errors are at most `η²`, relative to the second moments.  `bxS_near` : all second moments are comparable.  `bxS_fin` : all mixed moments are close.
-/
open MeasureTheory Finset FlatTriviality
open scoped ENNReal NNReal
namespace Rg
open DSTriviality DSTriviality.PhiFour DSTriviality.Flat
open DSTriviality.Src (lin)
open DSTriviality.Current (Z4 zb mem_zb nrm)

/-- The part of `f` near the origin. -/
noncomputable def bxS_tr (R : ℕ) (f : Z4 → ℝ) (x : Z4) : ℝ := if R < nrm x then 0 else f x

lemma bxS_mf_diag {ι : Type} [Fintype ι] [DecidableEq ι] (lam b : ι → ℝ) (K : Matrix ι ι ℝ) (d h : ι → ℝ) :
    mf lam b (K + Matrix.diagonal d) h = mf lam (fun x => b x - d x) K h := by
  ext z; unfold mf S2; exact sum_congr rfl fun x _ => by rw [bxS_avg_diag]

/-- The errors are small. -/
structure bxS_Err (l b a t : ℝ) (n : ℕ) [NeZero n] (V : Finset Z4) (bT : Tor n → ℝ) (β : Z4 → ℝ) (R : ℕ) (η : ℝ) : Prop where
  η0 : 0 ≤ η
  Rn : 2 * R < n
  I : ∀ γ : Z4 → ℝ, (∀ x, 0 ≤ γ x) → (∀ x, γ x ≤ β x) →
    avg (fun _ => l) (fun x : V => 2 * b + γ x) (bx_KL a t V) (fun φ => lin (fun x : V => bxS_wf a R x) φ ^ 2)
      ≤ η ^ 2 * (1 + avg (fun _ => l) (fun x : V => 2 * b + γ x) (bx_KL a t V) fun φ => lin (fun x : V => bxS_w a x) φ ^ 2) ∧
    PhiFour.BB (fun _ => l) (fun x : V => 2 * b + γ x) (bx_KL a t V) (Matrix.diagonal fun x : V => β x) (fun x : V => bxS_wn a R x)
      ≤ η ^ 2 * (1 + avg (fun _ => l) (fun x : V => 2 * b + γ x) (bx_KL a t V) fun φ => lin (fun x : V => bxS_w a x) φ ^ 2) ^ 2
  M : PhiFour.BB (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_nK V) (bxS_nK V - bxS_KD n V) (fun x : V => bxS_wn a R x) ≤ η ^ 2
  T : PhiFour.BB (fun _ => l) bT (bx_tK n) (bx_tK n - bxS_tC n) (fun x => bxS_wn a R (bxS_c x)) ≤ η ^ 2
  F : avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wf a R (bxS_c x)) φ ^ 2) ≤ η ^ 2

lemma bxS_inv {s s' δ Λ : ℝ} (s0 : 0 ≤ s) (s0' : 0 ≤ s') (Λ1 : 1 ≤ Λ) (h : 1 / (1 + s) - δ ≤ 1 / (1 + s')) (hs : s ≤ Λ) (hδ : 4 * Λ * δ ≤ 1) : s' ≤ 4 * Λ := by
  have h1 : 1 / (2 * Λ) ≤ 1 / (1 + s) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : δ ≤ 1 / (4 * Λ) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h3 : 1 / (2 * Λ) = 1 / (4 * Λ) + 1 / (4 * Λ) := by field_simp; norm_num
  have h4 : 1 / (4 * Λ) ≤ 1 / (1 + s') := by linarith
  have := (one_div_le_one_div (by linarith) (by linarith)).1 h4
  linarith

section
variable {l b a t : ℝ} {n : ℕ} [NeZero n] {V : Finset Z4} {bT : Tor n → ℝ} {β : Z4 → ℝ} {R : ℕ} {η : ℝ}

/-- Sums over the cube of the torus. -/
lemma bxS_lin_e (E : ∀ x : Tor n, bxS_c x ∈ V) (Rn : 2 * R < n) (f : Z4 → ℝ) (φ : V → ℝ) :
    lin (fun x : V => bxS_tr R f x) φ = lin (fun z : Tor n => bxS_tr R f (bxS_c z)) fun z => φ (bxS_e E z) := by
  classical
  unfold lin
  refine Eq.trans ?_ (sum_map univ (bxS_e E) fun x : V => bxS_tr R f x * φ x)
  refine (sum_subset (subset_univ _) fun x _ hx => ?_).symm
  have : R < nrm x.1 := by
    by_contra k
    refine hx (mem_map.2 ⟨pr n x, mem_univ _, Subtype.ext ?_⟩)
    exact bxS_c_pr (by omega)
  unfold bxS_tr
  dsimp only
  rw [ite_eq_left this, zero_mul]

/-- `S` of `X` in the cube is given by the near part. -/
lemma bxS_full (H : bxS_Set l b a t n V bT β) (G : bxS_Err l b a t n V bT β R η) (η1 : 4 * η ^ 2 ≤ 1) {γ : Z4 → ℝ} (γ0 : ∀ x, 0 ≤ γ x) (γβ : ∀ x, γ x ≤ β x) :
    1 + avg (fun _ => l) (fun x : V => 2 * b + γ x) (bx_KL a t V) (fun φ => lin (fun x : V => bxS_w a x) φ ^ 2)
      ≤ 4 * (1 + avg (fun _ => l) (fun x : V => 2 * b + γ x) (bx_KL a t V) fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) := by
  have h1 := bxS_sq_add (lam := fun _ : V => l) (b := fun x : V => 2 * b + γ x) (fun _ => H.l0) (bx_KL a t V) (fun x : V => bxS_wn a R x) (fun x : V => bxS_wf a R x)
  simp only [bxS_wnf] at h1
  have h2 := (G.I γ γ0 γβ).1
  have h3 := avg_nonneg' (lam := fun _ : V => l) (b := fun x : V => 2 * b + γ x) (fun _ => H.l0) (bx_KL a t V) (p := fun φ => lin (fun x : V => bxS_w a x) φ ^ 2) fun _ => sq_nonneg _
  have h4 := avg_nonneg' (lam := fun _ : V => l) (b := fun x : V => 2 * b + γ x) (fun _ => H.l0) (bx_KL a t V) (p := fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) fun _ => sq_nonneg _
  nlinarith

/-- The near second moments in the four systems. -/
theorem bxS_near (H : bxS_Set l b a t n V bT β) (G : bxS_Err l b a t n V bT β R η) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (η1 : 256 * Λ * η ^ 2 ≤ 1)
    (h : avg (fun _ => l) (fun _ : V => 2 * b) (bx_KL a t V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) ≤ Λ ∨
      avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) ≤ Λ) :
    avg (fun _ => l) (fun _ : V => 2 * b) (bx_KL a t V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) ≤ 16 * Λ ∧
    avg (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_nK V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) ≤ 16 * Λ ∧
    avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) ≤ 16 * Λ := by
  have hl : ∀ _ : V, 0 < l := fun _ => H.l0
  have hl' : ∀ _ : Tor n, 0 < l := fun _ => H.l0
  have e4 : 4 * η ^ 2 ≤ 1 := by nlinarith [sq_nonneg η]
  have w0 : ∀ x : V, 0 ≤ bxS_wn a R x := fun x => bxS_wn_nn H.a0 R x
  have w0' : ∀ x : Tor n, 0 ≤ bxS_wn a R (bxS_c x) := fun x => bxS_wn_nn H.a0 R _
  set SI := avg (fun _ => l) (fun _ : V => 2 * b) (bx_KL a t V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) with hSI
  set SM := avg (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_nK V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) with hSM
  set SD := avg (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_KD n V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) with hSD
  set ST := avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) with hST
  have SI0 : 0 ≤ SI := avg_nonneg' hl _ fun _ => sq_nonneg _
  have SM0 : 0 ≤ SM := avg_nonneg' hl _ fun _ => sq_nonneg _
  have SD0 : 0 ≤ SD := avg_nonneg' hl _ fun _ => sq_nonneg _
  have ST0 : 0 ≤ ST := avg_nonneg' hl' _ fun _ => sq_nonneg _
  have dβ : EntryNonneg (Matrix.diagonal fun x : V => β x) := fun x y => by rw [Matrix.diagonal_apply]; split_ifs; exacts [H.β0 _, le_rfl]
  have eI : SI = avg (fun _ => l) (fun x : V => 2 * b + β x) (bx_KL a t V + Matrix.diagonal fun x : V => β x) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) := bxS_avI _
  have eM : SM = avg (fun _ => l) (fun x : V => 2 * b + β x) (bx_KL a t V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) := (bxS_avM _).symm
  have MI : SM ≤ SI := by
    rw [eI, eM, bxS_sq hl, bxS_sq hl]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mf_mono hl (bxS_KL_nn H.t0) (fun x y => by rw [Matrix.add_apply]; linarith [dβ x y]) w0 (fun _ => le_rfl) x) (w0 x)
  have DM : SD ≤ SM := by
    rw [hSD, hSM, bxS_sq hl, bxS_sq hl]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mf_mono hl bxS_KD_nn bxS_KD_le w0 (fun _ => le_rfl) x) (w0 x)
  have eD : SD = avg (fun _ => l) bT (bxS_tC n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) := by
    rw [← bxS_avD H]
    exact congrArg (avg (fun _ : V => l) (fun x : V => bxS_bM b a t β x) (bxS_KD n V)) (funext fun φ => congrArg (· ^ 2) (bxS_lin_e H.emb G.Rn (bxS_w a) φ))
  have DT : SD ≤ ST := by
    rw [eD, hST, bxS_sq hl', bxS_sq hl']
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mf_mono hl' bxS_tC_nn bxS_tC_le w0' (fun _ => le_rfl) x) (w0' x)
  -- `M` against `I`
  have gI : 1 / (1 + SM) - 16 * η ^ 2 ≤ 1 / (1 + SI) := by
    rw [eI, eM]
    refine sq_grow hl (bxS_KL_nn H.t0) dβ w0 fun s s0 s1 => ?_
    have γ0 : ∀ x, 0 ≤ (1 - s) * β x := fun x => mul_nonneg (by linarith) (H.β0 x)
    have γβ : ∀ x, (1 - s) * β x ≤ β x := fun x => by nlinarith [H.β0 x]
    have e1 : bx_KL a t V + s • Matrix.diagonal (fun x : V => β x) = bx_KL a t V + Matrix.diagonal fun x : V => s * β x := by
      rw [← Matrix.diagonal_smul]; rfl
    have e2 : (fun x : V => 2 * b + β x - s * β x) = fun x : V => 2 * b + (1 - s) * β x := by ext x; ring
    unfold PhiFour.BB
    rw [e1, bxS_mf_diag, bxS_avg_diag, e2]
    have h1 := (G.I (fun x => (1 - s) * β x) γ0 γβ).2
    have h2 := bxS_full H G e4 γ0 γβ
    refine h1.trans ?_
    have h3 := avg_nonneg' (lam := fun _ : V => l) (b := fun x : V => 2 * b + (1 - s) * β x) hl (bx_KL a t V) (p := fun φ => lin (fun x : V => bxS_w a x) φ ^ 2) fun _ => sq_nonneg _
    have h4 := pow_le_pow_left₀ (by linarith) h2 2
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg η)
    refine h5.trans (le_of_eq (by ring))
  have grow : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {β' : ι → ℝ} {K K' : Matrix ι ι ℝ} {g : ι → ℝ}, EntryNonneg K' → (∀ x y, K' x y ≤ K x y) → (∀ x, 0 ≤ g x) →
      PhiFour.BB (fun _ => l) β' K (K - K') g ≤ η ^ 2 →
      1 / (1 + avg (fun _ => l) β' K' fun φ => lin g φ ^ 2) - η ^ 2 ≤ 1 / (1 + avg (fun _ => l) β' K fun φ => lin g φ ^ 2) := fun {ι} _ _ {β' K K' g} n1 n2 n3 n4 => by
    have hl : ∀ _ : ι, 0 < l := fun _ => H.l0
    have nB : EntryNonneg (K - K') := fun x y => by rw [Matrix.sub_apply]; linarith [n2 x y]
    have e : K = K' + (K - K') := by abel
    have := sq_grow (b := β') hl n1 nB n3 (δ := η ^ 2) fun s s0 s1 => by
      have q := BB_mono (b := β') hl (line_nn hl n1 nB s0) (line_le hl nB s1) nB n3
      rw [← e] at q
      have p := avg_nonneg' (b := β') hl (K' + s • (K - K')) (p := fun φ => lin g φ ^ 2) fun _ => sq_nonneg _
      refine (q.trans n4).trans ?_
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith))
    rwa [← e] at this
  have gM : 1 / (1 + SD) - η ^ 2 ≤ 1 / (1 + SM) := grow bxS_KD_nn bxS_KD_le w0 G.M
  have gT : 1 / (1 + SD) - η ^ 2 ≤ 1 / (1 + ST) := by rw [eD]; exact grow bxS_tC_nn bxS_tC_le w0' G.T
  have sd : SD ≤ Λ := by rcases h with h | h <;> linarith
  have sm := bxS_inv SD0 SM0 Λ1 gM sd (by nlinarith [sq_nonneg η])
  have st := bxS_inv SD0 ST0 Λ1 gT sd (by nlinarith [sq_nonneg η])
  have si := bxS_inv (Λ := 4 * Λ) SM0 SI0 (by linarith) gI sm (by nlinarith [sq_nonneg η])
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Mixed moments** in the cube and on the torus. -/
theorem bxS_fin (H : bxS_Set l b a t n V bT β) (G : bxS_Err l b a t n V bT β R η) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (η1 : 256 * Λ * η ^ 2 ≤ 1)
    (h : avg (fun _ => l) (fun _ : V => 2 * b) (bx_KL a t V) (fun φ => lin (fun x : V => bxS_wn a R x) φ ^ 2) ≤ Λ ∨
      avg (fun _ => l) bT (bx_tK n) (fun φ => lin (fun x : Tor n => bxS_wn a R (bxS_c x)) φ ^ 2) ≤ Λ)
    {m : ℕ} {g : Fin m → Z4 → ℝ} (hg : ∀ i x, |g i x| ≤ bxS_w a x) {R' : ℕ} (RR : R ≤ R') :
    |avg (fun _ => l) (fun _ : V => 2 * b) (bx_KL a t V) (fun φ => ∏ i, lin (fun x : V => bxS_tr R' (g i) x) φ)
      - avg (fun _ => l) bT (bx_tK n) (fun φ => ∏ i, lin (fun x : Tor n => g i (bxS_c x)) φ)| ≤ 20 * ((2 * m).factorial * 8 ^ m) * √(69 * Λ) ^ m * (√(69 * Λ) * η) := by
  obtain ⟨si, sm, st⟩ := bxS_near H G Λ1 η1 h
  have hl : ∀ _ : V, 0 < l := fun _ => H.l0
  have hl' : ∀ _ : Tor n, 0 < l := fun _ => H.l0
  have e4 : 4 * η ^ 2 ≤ 1 := by nlinarith [sq_nonneg η]
  have w0 : ∀ x : V, 0 ≤ bxS_wn a R x := fun x => bxS_wn_nn H.a0 R x
  have w0' : ∀ x : Tor n, 0 ≤ bxS_wn a R (bxS_c x) := fun x => bxS_wn_nn H.a0 R _
  have dβ : EntryNonneg (Matrix.diagonal fun x : V => β x) := fun x y => by rw [Matrix.diagonal_apply]; split_ifs; exacts [H.β0 _, le_rfl]
  have η0 := G.η0
  set S := 69 * Λ with hS
  have S1 : 1 ≤ S := by linarith
  have qS : 1 ≤ √S := Real.one_le_sqrt.2 S1
  have S2' : √S * √S = S := Real.mul_self_sqrt (by linarith)
  have F1 : (1 : ℝ) ≤ (2 * m).factorial := by exact_mod_cast (2 * m).factorial_pos
  have F2 : (m.factorial : ℝ) ≤ (2 * m).factorial := by exact_mod_cast Nat.factorial_le (by omega)
  have E1 : (1 : ℝ) ≤ 8 ^ m := one_le_pow₀ (by norm_num)
  have P1 : (1 : ℝ) ≤ √S ^ m := one_le_pow₀ qS
  have ηS : √S * η ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_ |> fun h => (le_abs_self _).trans h
    calc √S * η * (√S * η) = S * η ^ 2 := by linear_combination η ^ 2 * S2'
      _ ≤ 1 := by nlinarith [sq_nonneg η]
  set E : ℝ := ((2 * m).factorial * 8 ^ m) * √S ^ m * (√S * η) with hE
  -- the two kinds of error
  have err1 : ∀ {D : ℝ}, 0 ≤ D → D ≤ S → (2 * m).factorial * 8 ^ m * √S ^ (m - 1) * √(η ^ 2 * D) ≤ E := fun {D} D0 hD => by
    rw [hE, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq η0, mul_comm η]
    have q1 : √S ^ (m - 1) ≤ √S ^ m := pow_le_pow_right₀ qS (Nat.sub_le _ _)
    have q2 : √D ≤ √S := Real.sqrt_le_sqrt hD
    gcongr
  have err2 : ∀ {δ : ℝ}, δ ≤ √S * η → 4 * m.factorial * √S ^ m * δ ≤ 4 * E := fun {δ} hδ => by
    rw [hE]
    have q0 : 0 ≤ √S * η := by positivity
    calc _ ≤ 4 * m.factorial * √S ^ m * (√S * η) := mul_le_mul_of_nonneg_left hδ (by positivity)
      _ ≤ 4 * ((2 * m).factorial * 8 ^ m) * √S ^ m * (√S * η) := by
          have : (m.factorial : ℝ) ≤ (2 * m).factorial * 8 ^ m := F2.trans (le_mul_of_one_le_right (by positivity) E1)
          gcongr
      _ = _ := by ring
  have δ1 : η ^ 2 * S ≤ √S * η := by
    calc η ^ 2 * S = (√S * η) * (√S * η) := by linear_combination -η ^ 2 * S2'
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ηS
  have δ1' : η ^ 2 * S ≤ 1 := δ1.trans ηS
  have δ2 : η ^ 2 ≤ η ^ 2 * S * S := by
    have : 1 ≤ S * S := one_le_mul_of_one_le_of_one_le S1 S1
    nlinarith [sq_nonneg η]
  have hgn : ∀ i x, |bxS_tr R (g i) x| ≤ bxS_wn a R x := fun i x => by
    unfold bxS_tr bxS_wn; split_ifs; exacts [by simp, hg i x]
  have fI := bxS_full (γ := fun _ => 0) H G e4 (fun _ => le_rfl) H.β0
  have gI := G.I (fun _ => 0) (fun _ => le_rfl) H.β0
  simp only [add_zero] at fI gI
  set SF := avg (fun _ => l) (fun _ : V => 2 * b) (bx_KL a t V) (fun φ => lin (fun x : V => bxS_w a x) φ ^ 2) with hSF
  have SF0 : 0 ≤ SF := avg_nonneg' hl _ fun _ => sq_nonneg _
  have SFS : 1 + SF ≤ S := by linarith
  -- 1. the far part in the cube
  have a1 : |avg (fun _ => l) (fun _ : V => 2 * b) (bx_KL a t V) (fun φ => ∏ i, lin (fun x : V => bxS_tr R' (g i) x) φ)
      - avg (fun _ => l) (fun _ : V => 2 * b) (bx_KL a t V) (fun φ => ∏ i, lin (fun x : V => bxS_tr R (g i) x) φ)| ≤ E := by
    refine (bx_mom_far hl (bxS_KL_nn H.t0) bxS_KL_symm (H := fun x : V => bxS_w a x) (G := fun x : V => bxS_wf a R x) (fun x => bxS_w_nn H.a0 x) (fun x => bxS_wf_nn H.a0 R x)
      (S := S) (ε := η ^ 2 * (1 + SF)) (by linarith) (by linarith) gI.1 _ _ ?_ ?_ ?_).trans (err1 (by linarith) SFS)
    · intro i x; unfold bxS_tr; split_ifs; exacts [by rw [abs_zero]; exact bxS_w_nn H.a0 x, hg i x]
    · intro i x; exact (hgn i x).trans (bxS_wn_le H.a0 R x)
    · intro i x; unfold bxS_tr bxS_wf
      split_ifs with h1 h2 h2
      · simpa using bxS_w_nn H.a0 x
      · omega
      · simpa using hg i x
      · simp
  -- 2. the added mass
  have a2 : |avg (fun _ => l) (fun _ : V => 2 * b) (bx_KL a t V) (fun φ => ∏ i, lin (fun x : V => bxS_tr R (g i) x) φ)
      - avg (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_nK V) (fun φ => ∏ i, lin (fun x : V => bxS_tr R (g i) x) φ)| ≤ 4 * E := by
    rw [bxS_avI (β := β), ← bxS_avM]
    refine (bx_mom_grow hl (bxS_KL_nn H.t0) dβ bxS_KL_symm (Matrix.isSymm_diagonal _) w0 (S := S) (δ := η ^ 2 * S) (by linarith) ?_ ?_ δ1' _ fun i x => hgn i x).trans (err2 δ1)
    · rw [← bxS_avI]; linarith
    · have e2 : (fun x : V => 2 * b + β x - β x) = fun _ : V => 2 * b := by ext x; ring
      unfold PhiFour.BB
      rw [bxS_mf_diag, e2]
      refine gI.2.trans ?_
      have := pow_le_pow_left₀ (by linarith) SFS 2
      nlinarith [sq_nonneg η]
  -- 3. the bonds that are cut in the cube
  have a3 : |avg (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_nK V) (fun φ => ∏ i, lin (fun x : V => bxS_tr R (g i) x) φ)
      - avg (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_KD n V) (fun φ => ∏ i, lin (fun x : V => bxS_tr R (g i) x) φ)| ≤ 4 * E := by
    have e : bxS_nK V = bxS_KD n V + (bxS_nK V - bxS_KD n V) := by abel
    have := bx_mom_grow (lam := fun _ : V => l) (b := fun x : V => bxS_bM b a t β x) hl (K := bxS_KD n V) (B := bxS_nK V - bxS_KD n V) bxS_KD_nn (fun x y => by rw [Matrix.sub_apply]; linarith [bxS_KD_le (n := n) x y])
      bxS_KD_symm (bxS_nK_symm.sub bxS_KD_symm) w0 (S := S) (δ := η ^ 2 * S) (by linarith) (by rw [← e]; linarith) (by rw [← e]; exact G.M.trans δ2) δ1' (fun i (x : V) => bxS_tr R (g i) x) fun i x => hgn i x
    rw [← e] at this
    exact this.trans (err2 δ1)
  -- 4. the bonds that are cut on the torus
  have e5 : avg (fun _ => l) (fun x : V => bxS_bM b a t β x) (bxS_KD n V) (fun φ => ∏ i, lin (fun x : V => bxS_tr R (g i) x) φ)
      = avg (fun _ => l) bT (bxS_tC n) fun φ => ∏ i, lin (fun x : Tor n => bxS_tr R (g i) (bxS_c x)) φ := by
    rw [← bxS_avD H]
    exact congrArg (avg (fun _ : V => l) (fun x : V => bxS_bM b a t β x) (bxS_KD n V)) (funext fun φ => prod_congr rfl fun i _ => bxS_lin_e H.emb G.Rn (g i) φ)
  have a4 : |avg (fun _ => l) bT (bx_tK n) (fun φ => ∏ i, lin (fun x : Tor n => bxS_tr R (g i) (bxS_c x)) φ)
      - avg (fun _ => l) bT (bxS_tC n) (fun φ => ∏ i, lin (fun x : Tor n => bxS_tr R (g i) (bxS_c x)) φ)| ≤ 4 * E := by
    have e : bx_tK n = bxS_tC n + (bx_tK n - bxS_tC n) := by abel
    have := bx_mom_grow (lam := fun _ : Tor n => l) (b := bT) hl' (K := bxS_tC n) (B := bx_tK n - bxS_tC n) bxS_tC_nn (fun x y => by rw [Matrix.sub_apply]; linarith [bxS_tC_le (n := n) x y])
      bxS_tC_symm (bx_tK_symm.sub bxS_tC_symm) w0' (S := S) (δ := η ^ 2 * S) (by linarith) (by rw [← e]; linarith) (by rw [← e]; exact G.T.trans δ2) δ1' (fun i (x : Tor n) => bxS_tr R (g i) (bxS_c x)) fun i x => hgn i _
    rw [← e] at this
    exact this.trans (err2 δ1)
  -- 5. the far part on the torus
  have a5 : |avg (fun _ => l) bT (bx_tK n) (fun φ => ∏ i, lin (fun x : Tor n => g i (bxS_c x)) φ)
      - avg (fun _ => l) bT (bx_tK n) (fun φ => ∏ i, lin (fun x : Tor n => bxS_tr R (g i) (bxS_c x)) φ)| ≤ E := by
    refine (bx_mom_far hl' bx_tK_nn bx_tK_symm (H := fun x : Tor n => bxS_w a (bxS_c x)) (G := fun x : Tor n => bxS_wf a R (bxS_c x)) (fun x => bxS_w_nn H.a0 _) (fun x => bxS_wf_nn H.a0 R _)
      (S := S) (ε := η ^ 2 * 1) (by linarith) ?_ (by rw [mul_one]; exact G.F) _ _ ?_ ?_ ?_).trans (err1 zero_le_one S1)
    · have h1 := bxS_sq_add (lam := fun _ : Tor n => l) (b := bT) hl' (bx_tK n) (fun x => bxS_wn a R (bxS_c x)) (fun x => bxS_wf a R (bxS_c x))
      simp only [bxS_wnf] at h1
      have := G.F; linarith
    · intro i x; exact hg i _
    · intro i x; exact (hgn i _).trans (bxS_wn_le H.a0 R _)
    · intro i x; unfold bxS_tr bxS_wf
      split_ifs with h1
      · simpa using hg i _
      · simp
  have E0 : 0 ≤ E := (abs_nonneg _).trans a1
  rw [e5] at a3
  have r1 := abs_le.1 a1; have r2 := abs_le.1 a2; have r3 := abs_le.1 a3; have r4 := abs_le.1 a4; have r5 := abs_le.1 a5
  refine (abs_le.2 ⟨?_, ?_⟩ : _ ≤ 20 * E).trans (le_of_eq (by rw [hE]; ring))
  · linarith [r1.1, r2.1, r3.1, r4.2, r5.2]
  · linarith [r1.2, r2.2, r3.2, r4.1, r5.1]
end
end Rg
