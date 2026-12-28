import FixedCoupling.RgStSpecU
/-!
# Shared PROVED tools 1: `circ`, `alg_J`, `alg_Rp` under ring homomorphisms and graph isomorphisms; Lemmas 4 and 5 of T6 in the Taylor norm
* `st_circ_map`, `st_Rp_map`, `st_Rp_congr`: values in a subring (`sd_Alg p φ`) against functions; only connected (small) sets matter.
* `st_T_circ`, `st_T_circ2`, `st_T_Rp`: `bnd_lemma4_first`, `bnd_lemma4_second`, `bnd_lemma5_torus` for functions of the field, at one field `φ`.
* `st_comps_image`, `st_circ_equiv`, `st_Rp_equiv`: `comps`, `circ` and `Rp` under an isomorphism of graphs.
-/
open Finset
open scoped NNReal ContDiff
local notation "ℝ≥0∞" => ENNReal
set_option linter.unusedSectionVars false
namespace Rg

section maps
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {R S : Type*} [CommRing R] [CommRing S]
theorem st_ext_map (f : R →+* S) (K : Finset α → R) (X : Finset α) : ext G (fun Y => f (K Y)) X = f (ext G K X) := by
  simp only [ext, map_prod]
theorem st_circ_map (f : R →+* S) (I : α → R) (K : Finset α → R) (X : Finset α) :
    circ G (fun b => f (I b)) (fun Y => f (K Y)) X = f (circ G I K X) := by
  simp only [circ, ext, map_sum, map_mul, map_prod]
theorem st_J_map (f : R →+* S) (sm : Finset α → Prop) (I : α → R) (J : α → Finset α → R) (X : Finset α) :
    alg_J sm (fun b => f (I b)) (fun b Y => f (J b Y)) X = f (alg_J sm I J X) := by
  unfold alg_J; split_ifs
  · simp only [map_sum, map_mul, map_prod]
  · rw [map_zero]
theorem st_Rp_map (f : R →+* S) (sm : Finset α → Prop) (Λ : Finset α) (I : α → R) (K : Finset α → R) (J : α → Finset α → R) (X : Finset α) :
    alg_Rp G sm Λ (fun b => f (I b)) (fun Y => f (K Y)) (fun b Y => f (J b Y)) X = f (alg_Rp G sm Λ I K J X) := by
  unfold alg_Rp
  simp only [map_sum]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun Z _ => sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [map_mul, map_prod, ← st_ext_map, map_sub, st_J_map]
  · rw [map_zero]
theorem st_J_congr {sm : Finset α → Prop} {I : α → R} {J J' : α → Finset α → R} (hJ : ∀ W, sm W → ∀ b ∈ W, J b W = J' b W) (X : Finset α) :
    alg_J sm I J X = alg_J sm I J' X := by
  unfold alg_J; split_ifs with h
  · exact sum_congr rfl fun b hb => by rw [hJ X h b hb]
  · rfl
/-- `Rp` uses `K` on connected sets, and `J_b(W)` for small `W ∋ b`. -/
theorem st_Rp_congr {sm : Finset α → Prop} {Λ : Finset α} {I : α → R} {K K' : Finset α → R} {J J' : α → Finset α → R}
    (hK : ∀ W, Conn G W → K W = K' W) (hJ : ∀ W, sm W → ∀ b ∈ W, J b W = J' b W) (X : Finset α) :
    alg_Rp G sm Λ I K J X = alg_Rp G sm Λ I K' J' X := by
  unfold alg_Rp
  refine sum_congr rfl fun Y _ => sum_congr rfl fun Z hZ => sum_congr rfl fun b hb => ?_
  classical
  have hs := (mem_filter.1 hZ).2.2
  have hb' := mem_pi.1 hb
  have e1 : ext G (fun W => K W - alg_J sm I J W) Y = ext G (fun W => K' W - alg_J sm I J' W) Y :=
    alg_ext_congr fun W _ hW => by simp only [hK W hW, st_J_congr hJ]
  have e2 : ∏ z ∈ (comps G Z).attach, ((∏ c ∈ z.1, I c) * J (b z.1 z.2) z.1) =
      ∏ z ∈ (comps G Z).attach, ((∏ c ∈ z.1, I c) * J' (b z.1 z.2) z.1) :=
    prod_congr rfl fun z _ => by rw [hJ z.1 (hs _ z.2) _ (hb' z.1 z.2)]
  rw [e1, e2]
end maps

section iso
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {G : SimpleGraph α} {G' : SimpleGraph β} (τ : α ≃ β) (hτ : ∀ a b, G'.Adj (τ a) (τ b) ↔ G.Adj a b)
include hτ
theorem st_Sep_image (X Y : Finset α) : Sep G' (X.image τ) (Y.image τ) ↔ Sep G X Y := by
  have m : ∀ (S : Finset α) a, τ a ∈ S.image τ ↔ a ∈ S := fun S a => by simp
  constructor
  · intro h x hx y hy hn
    rw [← hτ]; exact h _ ((m Y x).2 hx) _ ((m X y).2 hy) (fun h => hn ((m Y y).1 h))
  · intro h x hx y hy hn
    obtain ⟨x, rfl⟩ := τ.surjective x
    obtain ⟨y, rfl⟩ := τ.surjective y
    rw [hτ]; exact h _ ((m Y x).1 hx) _ ((m X y).1 hy) (fun h => hn ((m Y y).2 h))
theorem st_Conn_image (X : Finset α) : Conn G' (X.image τ) ↔ Conn G X := by
  rw [alg_conn_iff, alg_conn_iff, image_nonempty]
  refine and_congr Iff.rfl ⟨fun h S hS hn hs => ?_, fun h S hS hn hs => ?_⟩
  · exact image_injective τ.injective (h _ (image_subset_image hS) (hn.image _) ((st_Sep_image τ hτ X S).2 hs))
  · obtain ⟨S, hS', rfl⟩ := subset_image_iff.1 hS
    rw [h S (by exact_mod_cast hS') (image_nonempty.1 hn) ((st_Sep_image τ hτ X S).1 hs)]
theorem st_Small_image (X : Finset α) : Small G' (X.image τ) ↔ Small G X := by
  rw [Small, Small, st_Conn_image τ hτ, card_image_of_injective _ τ.injective]
theorem st_comps_image (X : Finset α) : comps G' (X.image τ) = (comps G X).image fun Y => Y.image τ := by
  ext Z
  simp only [alg_mem_comps, mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨S, hS, rfl⟩ := subset_image_iff.1 h1
    exact ⟨S, ⟨by exact_mod_cast hS, (st_Conn_image τ hτ S).1 h2, (st_Sep_image τ hτ X S).1 h3⟩, rfl⟩
  · rintro ⟨S, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨image_subset_image h1, (st_Conn_image τ hτ S).2 h2, (st_Sep_image τ hτ X S).2 h3⟩
variable {R : Type*} [CommRing R]
theorem st_ext_equiv (K : Finset β → R) (X : Finset α) : ext G' K (X.image τ) = ext G (fun Y => K (Y.image τ)) X := by
  rw [ext, st_comps_image τ hτ, prod_image fun _ _ _ _ h => image_injective τ.injective h]; rfl
theorem st_circ_equiv (I : β → R) (K : Finset β → R) (X : Finset α) :
    circ G' I K (X.image τ) = circ G (fun b => I (τ b)) (fun Y => K (Y.image τ)) X := by
  unfold circ
  rw [powerset_image, sum_image fun _ _ _ _ h => image_injective τ.injective h]
  refine sum_congr rfl fun Y _ => ?_
  rw [st_ext_equiv τ hτ, ← image_sdiff _ _ τ.injective, prod_image fun _ _ _ _ h => τ.injective h]
/-- `Rp` under an isomorphism of graphs. -/
theorem st_Rp_equiv (Λ : Finset α) (I : β → R) (K : Finset β → R) (J : β → Finset β → R) (X : Finset α) :
    alg_Rp G' (Small G') (Λ.image τ) I K J (X.image τ) =
      alg_Rp G (Small G) Λ (fun b => I (τ b)) (fun Y => K (Y.image τ)) (fun b Y => J (τ b) (Y.image τ)) X := by
  classical
  have inj := image_injective τ.injective
  have m : ∀ (S : Finset α) a, τ a ∈ S.image τ ↔ a ∈ S := fun S a => by simp
  have sub : ∀ S T : Finset α, S.image τ ⊆ T.image τ ↔ S ⊆ T := fun S T => image_subset_image_iff τ.injective
  have far : ∀ S T : Finset α, alg_Far G' (S.image τ) (T.image τ) ↔ alg_Far G S T := fun S T => by
    constructor
    · intro h x hx y hy
      have := h _ ((m S x).2 hx) _ ((m T y).2 hy)
      exact ⟨fun e => this.1 (e ▸ rfl), fun e => this.2 ((hτ x y).2 e)⟩
    · intro h x hx y hy
      obtain ⟨x, rfl⟩ := τ.surjective x
      obtain ⟨y, rfl⟩ := τ.surjective y
      have := h _ ((m S x).1 hx) _ ((m T y).1 hy)
      exact ⟨fun e => this.1 (τ.injective e), fun e => this.2 ((hτ x y).1 e)⟩
  have hull : ∀ b, alg_hull (Small G') (Λ.image τ) (τ b) = (alg_hull (Small G) Λ b).image τ := fun b => by
    ext y
    obtain ⟨y, rfl⟩ := τ.surjective y
    rw [m]
    simp only [alg_hull, mem_sup, mem_filter, mem_powerset, id]
    constructor
    · rintro ⟨S, ⟨h1, h2, h3⟩, h4⟩
      obtain ⟨S, hS, rfl⟩ := subset_image_iff.1 h1
      exact ⟨S, ⟨by exact_mod_cast hS, (st_Small_image τ hτ S).1 h2, (m S b).1 h3⟩, (m S y).1 h4⟩
    · rintro ⟨S, ⟨h1, h2, h3⟩, h4⟩
      exact ⟨S.image τ, ⟨image_subset_image h1, (st_Small_image τ hτ S).2 h2, (m S b).2 h3⟩, (m S y).2 h4⟩
  let e : Finset α × α ≃ Finset β × β := (Equiv.finsetCongr τ).prodCongr τ
  have he : ∀ s, e s = (s.1.image τ, τ s.2) := fun s => Prod.ext (by change s.1.map τ.toEmbedding = _; rw [map_eq_image]; rfl) rfl
  let E : Finset α × Finset (Finset α × α) ≃ Finset β × Finset (Finset β × β) := (Equiv.finsetCongr τ).prodCongr (Equiv.finsetCongr e)
  have hE : ∀ q, E q = (q.1.image τ, q.2.image e) := fun q => Prod.ext (by change q.1.map τ.toEmbedding = _; rw [map_eq_image]; rfl)
    (by change q.2.map e.toEmbedding = _; rw [map_eq_image]; rfl)
  have supf : ∀ S : Finset (Finset α × α), (S.image e).sup Prod.fst = (S.sup Prod.fst).image τ := fun S => by
    ext y
    obtain ⟨y, rfl⟩ := τ.surjective y
    rw [m]
    simp only [mem_sup, mem_image, exists_exists_and_eq_and, he, m]
  have supH : ∀ S : Finset (Finset α × α), alg_H (Small G') (Λ.image τ) (S.image e) = (alg_H (Small G) Λ S).image τ := fun S => by
    ext y
    obtain ⟨y, rfl⟩ := τ.surjective y
    rw [m]
    simp only [alg_H, mem_sup, mem_image, exists_exists_and_eq_and, he, hull, m]
  rw [alg_Rp_eq (fun _ h => h.1), alg_Rp_eq (fun _ h => h.1)]
  symm
  refine sum_equiv E (fun q => ?_) fun q _ => ?_
  · simp only [mem_filter, alg_mem_D, hE, supf, supH, far, sub, ← image_union, inj.eq_iff, image_eq_empty,
      card_image_of_injective _ e.injective, alg_Valid, forall_mem_image, he, st_Small_image τ hτ, m, ne_eq, Prod.mk.injEq]
    simp only [EmbeddingLike.apply_eq_iff_eq, ← Prod.ext_iff]
  · have hJ : ∀ W, alg_J (Small G') I J (W.image τ) = alg_J (Small G) (fun b => I (τ b)) (fun b Y => J (τ b) (Y.image τ)) W := fun W => by
      simp only [alg_J, st_Small_image τ hτ, sum_image fun _ _ _ _ h => τ.injective h, prod_image fun _ _ _ _ h => τ.injective h]
    simp only [alg_term, hE, supf, ← image_union, ← image_sdiff _ _ τ.injective, prod_image fun _ _ _ _ h => τ.injective h,
      st_ext_equiv τ hτ, hJ, alg_val, prod_image fun _ _ _ _ h => e.injective h, he]
end iso

section taylor
variable {L N j : ℕ} [NeZero L] {p : Seminorm ℝ (st_Fld L N)} {φ : st_Fld L N}
theorem st_N_le {F : sd_Alg p φ} {r : ℝ} (hr : 0 ≤ r) : sd_N p φ F ≤ r ↔ norm_T p (F : st_Fn L N) φ ≤ ENNReal.ofReal r :=
  (ENNReal.le_ofReal_iff_toReal_le F.2.2 hr).symm
theorem st_circ_lift {I : st_Blk L N j → st_Fn L N} {K : st_Act L N j} {I' : st_Blk L N j → sd_Alg p φ} {K' : Finset (st_Blk L N j) → sd_Alg p φ}
    (hI : ∀ b, (I' b : st_Fn L N) = I b) (hK : ∀ W, Conn (st_G L N j) W → (K' W : st_Fn L N) = K W) (X) :
    ((circ (st_G L N j) I' K' X : sd_Alg p φ) : st_Fn L N) = circ (st_G L N j) I K X := by
  rw [← Subring.subtype_apply, ← st_circ_map]
  exact alg_circ_congr (fun b _ => hI b) fun W _ hW => hK W hW
open Classical in
/-- An activity with values in the algebra of Taylor-normed functions, zero where it is not defined. -/
noncomputable def st_lift (p : Seminorm ℝ (st_Fld L N)) (φ : st_Fld L N) (F : st_Fn L N) : sd_Alg p φ :=
  if h : ContDiff ℝ ∞ F ∧ norm_T p F φ ≠ ⊤ then ⟨F, h⟩ else 0
theorem st_lift_coe {F : st_Fn L N} (h : ContDiff ℝ ∞ F) (h' : norm_T p F φ ≠ ⊤) : (st_lift p φ F : st_Fn L N) = F := by
  rw [st_lift, dite_eq_left ⟨h, h'⟩]
private theorem st_ne {F : st_Fn L N} {r : ℝ} (h : norm_T p F φ ≤ ENNReal.ofReal r) : norm_T p F φ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
private theorem st_w0 {ρ : ℝ} (hρ : 0 < ρ) (W : Finset (st_Blk L N j)) : 0 ≤ wt (st_G L N j) ρ W := by unfold wt; positivity

/-- **Lemma 4 of T6** (`bnd_lemma4_first`, `bnd_lemma4_second`) for functions of the field, at one field. -/
theorem st_T_circ {dI : st_Blk L N j → st_Fn L N} {K : st_Act L N j} {g : st_Blk L N j → ℝ} (hg : ∀ b, 0 ≤ g b) {ρ a δ A : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (h2 : 2 ≤ ρ ^ (-(a * δ))) (hA : 0 ≤ A) (hAρ : A ≤ ρ ^ (16 * a)) (sI : ∀ b, ContDiff ℝ ∞ (dI b))
    (hI : ∀ b, norm_T p (dI b) φ ≤ ENNReal.ofReal (A * g b)) (sK : ∀ W, Conn (st_G L N j) W → ContDiff ℝ ∞ (K W))
    (hK : ∀ W, Conn (st_G L N j) W → norm_T p (K W) φ ≤ ENNReal.ofReal (A * wt (st_G L N j) ρ W ^ a * ∏ b ∈ W, g b))
    {X : Finset (st_Blk L N j)} (hX : Conn (st_G L N j) X) :
    norm_T p (circ (st_G L N j) dI K X) φ ≤ ENNReal.ofReal (2 ^ 16 * A * wt (st_G L N j) ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b) ∧
    (A ≤ ρ ^ (32 * a) → norm_T p (circ (st_G L N j) dI K X - K X - if X.card = 1 then ∏ b ∈ X, dI b else 0) φ ≤
      ENNReal.ofReal (2 ^ 16 * A ^ (3 / 2 : ℝ) * wt (st_G L N j) ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b)) := by
  have r0 : ∀ (x : ℝ) (W : Finset (st_Blk L N j)), 0 ≤ wt (st_G L N j) ρ W ^ x * ∏ b ∈ W, g b := fun x W =>
    mul_nonneg (Real.rpow_nonneg (st_w0 hρ W) _) (prod_nonneg fun b _ => hg b)
  have eI : ∀ b, (st_lift p φ (dI b) : st_Fn L N) = dI b := fun b => st_lift_coe (sI b) (st_ne (hI b))
  have eK : ∀ W, Conn (st_G L N j) W → (st_lift p φ (K W) : st_Fn L N) = K W := fun W h => st_lift_coe (sK W h) (st_ne (hK W h))
  have hI' : ∀ b, sd_N p φ (st_lift p φ (dI b)) ≤ A * g b := fun b => (st_N_le (mul_nonneg hA (hg b))).2 (by rw [eI]; exact hI b)
  have hK' : ∀ W, Conn (st_G L N j) W → sd_N p φ (st_lift p φ (K W)) ≤ A * wt (st_G L N j) ρ W ^ a * ∏ b ∈ W, g b := fun W h =>
    (st_N_le (by rw [mul_assoc]; exact mul_nonneg hA (r0 a W))).2 (by rw [eK W h]; exact hK W h)
  have ec := st_circ_lift (p := p) (φ := φ) eI eK X
  constructor
  · have := (st_N_le (by rw [mul_assoc]; exact mul_nonneg (by positivity) (r0 _ X))).1
      (bnd_lemma4_first (sd_N p φ) hg hρ hρ1 ha h2 hA hAρ hI' hK' hX)
    rwa [ec] at this
  · intro h32
    have := (st_N_le (by rw [mul_assoc]; exact mul_nonneg (by positivity) (r0 _ X))).1
      (bnd_lemma4_second (sd_N p φ) hg hρ hρ1 ha h2 hA h32 hI' hK' hX)
    convert this using 2
    rw [← Subring.subtype_apply, map_sub, map_sub]
    simp only [Subring.subtype_apply]
    rw [ec, eK X hX]
    congr 1
    split_ifs
    · rw [← Subring.subtype_apply, map_prod]; exact prod_congr rfl fun b _ => (eI b).symm
    · rfl

/-- **Lemma 5 of T6** (`bnd_lemma5_torus`) for functions of the field, at one field. -/
theorem st_T_Rp {I : st_Blk L N j → st_Fn L N} {K : st_Act L N j} {J : st_Blk L N j → Finset (st_Blk L N j) → st_Fn L N}
    {g : st_Blk L N j → ℝ} (hg : ∀ b, 0 ≤ g b) {ρ a δ C α₁ α₂ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 < a) (hC : 1 ≤ C)
    (hC' : 4 * C ≤ ρ ^ (-(a * δ))) (h1 : 0 ≤ α₁) (h1' : α₁ ≤ ρ ^ (4 * a * (31 ^ 4 : ℕ))) (h2 : 0 ≤ α₂) (h2' : α₂ ≤ ρ ^ (16 * a))
    (sI : ∀ b, ContDiff ℝ ∞ (I b)) (hI : ∀ b, norm_T p (I b) φ ≤ ENNReal.ofReal (C * g b))
    (sJ : ∀ W, Small (st_G L N j) W → ∀ b ∈ W, ContDiff ℝ ∞ (J b W) ∧ norm_T p (J b W) φ ≠ ⊤)
    (hJ : ∀ W, Small (st_G L N j) W → ∀ b ∈ W, norm_T p ((∏ c ∈ W, I c) * J b W) φ ≤ ENNReal.ofReal (α₁ * ∏ c ∈ W, g c))
    (sK : ∀ W, Conn (st_G L N j) W → ContDiff ℝ ∞ (K W) ∧ norm_T p (K W) φ ≠ ⊤)
    (hK : ∀ W, Conn (st_G L N j) W → norm_T p (K W - alg_J (Small (st_G L N j)) I J W) φ ≤
      ENNReal.ofReal (α₂ * wt (st_G L N j) ρ W ^ a * ∏ c ∈ W, g c)) {X : Finset (st_Blk L N j)} (hX : Conn (st_G L N j) X) :
    norm_T p (alg_Rp (st_G L N j) (Small (st_G L N j)) univ I K J X) φ ≤
      ENNReal.ofReal ((4 * C) ^ 16 * (α₁ ^ (3 / 2 : ℝ) + α₂) * wt (st_G L N j) ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b) ∧
    norm_T p (alg_Rp (st_G L N j) (Small (st_G L N j)) univ I K J X - (K X - alg_J (Small (st_G L N j)) I J X)) φ ≤
      ENNReal.ofReal ((4 * C) ^ 16 * (α₁ ^ (3 / 2 : ℝ) + α₁ ^ (1 / 2 : ℝ) * α₂) * wt (st_G L N j) ρ X ^ (a * (1 - δ)) * ∏ b ∈ X, g b) := by
  have hC0 : 0 ≤ C := by linarith
  have r0 : ∀ (x : ℝ) (W : Finset (st_Blk L N j)), 0 ≤ wt (st_G L N j) ρ W ^ x * ∏ b ∈ W, g b := fun x W =>
    mul_nonneg (Real.rpow_nonneg (st_w0 hρ W) _) (prod_nonneg fun b _ => hg b)
  have eI : ∀ b, (st_lift p φ (I b) : st_Fn L N) = I b := fun b => st_lift_coe (sI b) (st_ne (hI b))
  have eK : ∀ W, Conn (st_G L N j) W → (st_lift p φ (K W) : st_Fn L N) = K W := fun W h => st_lift_coe (sK W h).1 (sK W h).2
  have eJ : ∀ W, Small (st_G L N j) W → ∀ b ∈ W, (st_lift p φ (J b W) : st_Fn L N) = J b W := fun W h b hb =>
    st_lift_coe (sJ W h b hb).1 (sJ W h b hb).2
  have ecJ : ∀ W, ((alg_J (Small (st_G L N j)) (fun b => st_lift p φ (I b)) (fun b W => st_lift p φ (J b W)) W : sd_Alg p φ) : st_Fn L N) =
      alg_J (Small (st_G L N j)) I J W := fun W => by
    rw [← Subring.subtype_apply, ← st_J_map]
    simp only [Subring.subtype_apply, eI]
    exact st_J_congr eJ W
  have ecR : ((alg_Rp (st_G L N j) (Small (st_G L N j)) univ (fun b => st_lift p φ (I b)) (fun W => st_lift p φ (K W))
      (fun b W => st_lift p φ (J b W)) X : sd_Alg p φ) : st_Fn L N) = alg_Rp (st_G L N j) (Small (st_G L N j)) univ I K J X := by
    rw [← Subring.subtype_apply, ← st_Rp_map]
    simp only [Subring.subtype_apply, eI]
    exact st_Rp_congr eK eJ X
  have H : bnd_Hyp5 (st_G L N j) (sd_N p φ) (31 ^ 4) (fun b => st_lift p φ (I b)) (fun W => st_lift p φ (K W))
      (fun b W => st_lift p φ (J b W)) g ρ a δ C α₁ α₂ :=
    ⟨hg, hρ, hρ1, ha, hC, hC', h1, h1', h2, h2', fun b => (st_N_le (mul_nonneg hC0 (hg b))).2 (by rw [eI]; exact hI b),
      fun W hW b hb => (st_N_le (mul_nonneg h1 (prod_nonneg fun b _ => hg b))).2 (by
        rw [← Subring.subtype_apply, map_mul, map_prod]
        simp only [Subring.subtype_apply, eI, eJ W hW b hb]; exact hJ W hW b hb),
      fun W hW => (st_N_le (by rw [mul_assoc]; exact mul_nonneg h2 (r0 a W))).2 (by
        rw [← Subring.subtype_apply, map_sub]
        have := ecJ W
        simp only [Subring.subtype_apply, eK W hW]; erw [this]; exact hK W hW)⟩
  obtain ⟨u, v⟩ := bnd_lemma5_torus (L ^ (N - j)) H univ hX
  constructor
  · have := (st_N_le (by rw [mul_assoc]; exact mul_nonneg (by positivity) (r0 _ X))).1 u
    rwa [ecR] at this
  · have := (st_N_le (by rw [mul_assoc]; exact mul_nonneg (by positivity) (r0 _ X))).1 v
    rw [← Subring.subtype_apply, map_sub, map_sub] at this
    simp only [Subring.subtype_apply] at this
    rw [ecR, eK X hX] at this
    have h := ecJ X
    erw [h] at this
    exact this
end taylor
end Rg
