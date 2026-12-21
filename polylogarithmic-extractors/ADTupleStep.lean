module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import Mathlib.GroupTheory.Index
public import ADNoise
import ADGrowth

/-! # Compression of linear forms (Theorem 2.1, `thm:tuple`)

Shannon calculus for random variables on a finite sample space, measured through
`recordEntropy` of their kernels.
-/

public section
noncomputable section

namespace ApproximateDuality

open scoped BigOperators
open Classical

namespace Tuple

variable {Ω α β γ κ : Type} [Fintype Ω]

/-! ## Events and entropy on a sample space -/

/-- Shannon's formula `H(L) = -E log₂ P(L = L x)`. -/
theorem ent_eq (p : Law Ω) (L : Ω → β) :
    ent p L = -∑ x, p.mass x * bits (prob p L (L x)) := by
  simp only [ent, recordEntropy, prob]

/-- The tuple convention writes the value first in the test for membership in a level set. -/
theorem prob_eq_pmass (p : Law Ω) (L : Ω → β) (ℓ : β) :
    prob p L ℓ = pmass p.mass L ℓ :=
  Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl

/-- Probabilities are nonnegative. -/
theorem prob_nonneg (p : Law Ω) (L : Ω → β) (ℓ : β) : 0 ≤ prob p L ℓ := by
  rw [prob_eq_pmass]
  exact pmass_nonneg p L ℓ

/-- Probabilities are at most one. -/
theorem prob_le_one (p : Law Ω) (L : Ω → β) (ℓ : β) : prob p L ℓ ≤ 1 := by
  rw [← p.total]
  exact Finset.sum_le_sum fun y _ => by split_ifs <;> simp [p.nonneg y]

/-- The class of a support point has positive probability. -/
theorem prob_pos (p : Law Ω) (L : Ω → β) {x : Ω} (hx : p.mass x ≠ 0) :
    0 < prob p L (L x) :=
  atom_pos p L (lt_of_le_of_ne (p.nonneg x) (Ne.symm hx))

/-- Entropy is nonnegative. -/
theorem ent_nonneg (p : Law Ω) (L : Ω → β) : 0 ≤ ent p L := by
  rw [ent_eq, neg_nonneg]
  exact Finset.sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (p.nonneg x)
    (bits_nonpos (prob_nonneg p L _) (prob_le_one p L _))

/-- Entropy depends only on the kernel of the variable on the support. -/
theorem ent_congr (p : Law Ω) (f : Ω → β) (g : Ω → γ)
    (h : ∀ x y, p.mass x ≠ 0 → p.mass y ≠ 0 → (f x = f y ↔ g x = g y)) :
    ent p f = ent p g :=
  ent_congr_supp p f g fun x y hx hy => h x y hx.ne' hy.ne'

/-- Data processing: a variable determined by `f` has at most the entropy of `f`. -/
theorem ent_le_of_det (p : Law Ω) (f : Ω → β) (g : Ω → γ)
    (h : ∀ x y, p.mass x ≠ 0 → p.mass y ≠ 0 → f x = f y → g x = g y) :
    ent p g ≤ ent p f :=
  ent_le_of_det_supp p f g fun x y hx hy => h x y hx.ne' hy.ne'

/-! ## Conditional laws and the chain rule -/

/-- Masses of a conditional law on a non-null event. -/
theorem cond_mass (p : Law Ω) (L : Ω → β) {ℓ : β} (h : 0 < prob p L ℓ) (y : Ω) :
    (condLaw p L ℓ).mass y = if ℓ = L y then p.mass y / prob p L ℓ else 0 := by
  rw [prob_eq_pmass] at h ⊢
  rw [condLaw_mass p L h]
  exact if_congr eq_comm rfl rfl

/-- Averaging conditional expectations over the label recovers the expectation. -/
theorem tower (p : Law Ω) (L : Ω → β) (Ψ : β → Ω → ℝ) :
    ∑ x, p.mass x * ∑ y, (condLaw p L (L x)).mass y * Ψ (L x) y =
      ∑ y, p.mass y * Ψ (L y) y := by
  have h1 : ∀ x, p.mass x * ∑ y, (condLaw p L (L x)).mass y * Ψ (L x) y =
      ∑ y, p.mass x * (if L x = L y then
        p.mass y * (prob p L (L y))⁻¹ * Ψ (L y) y else 0) := by
    intro x
    by_cases hx : p.mass x = 0
    · simp [hx]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [cond_mass p L (prob_pos p L hx)]
    by_cases hxy : L x = L y <;> simp [hxy, div_eq_mul_inv]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 : ∑ x, p.mass x * (if L x = L y then
      p.mass y * (prob p L (L y))⁻¹ * Ψ (L y) y else 0) =
      (p.mass y * (prob p L (L y))⁻¹ * Ψ (L y) y) * prob p L (L y) := by
    rw [prob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxy : L x = L y
    · simp [hxy]; ring
    · simp [hxy, Ne.symm hxy]
  rw [h2]
  by_cases hy : p.mass y = 0
  · simp [hy]
  field_simp [(prob_pos p L hy).ne']

/-- Conditional probability `P(f = f y | L = L y) = P(L, f) / P(L)`. -/
theorem prob_cond (p : Law Ω) (L : Ω → β) (f : Ω → γ) {y : Ω} (hy : p.mass y ≠ 0) :
    prob (condLaw p L (L y)) f (f y) =
      prob p (fun x => (L x, f x)) (L y, f y) / prob p L (L y) := by
  rw [prob, prob, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [cond_mass p L (prob_pos p L hy)]
  by_cases h1 : f y = f w <;> by_cases h2 : L y = L w <;> simp [h1, h2, div_eq_mul_inv]

/-- Chain rule: the entropy of a pair is the entropy of `L` plus the mean conditional
entropy of `f` given `L`. -/
theorem chain (p : Law Ω) (L : Ω → β) (f : Ω → γ) :
    ent p (fun x => (L x, f x)) = ent p L + ∑ x, p.mass x * ent (condLaw p L (L x)) f := by
  have h1 : ∀ x, p.mass x * ent (condLaw p L (L x)) f =
      p.mass x * ∑ y, (condLaw p L (L x)).mass y * -bits (prob (condLaw p L (L x)) f (f y)) :=
    fun x => by rw [ent_eq]; simp [Finset.sum_neg_distrib, mul_neg]
  have ht := tower p L (fun ℓ y => -bits (prob (condLaw p L ℓ) f (f y)))
  rw [Finset.sum_congr rfl fun x _ => h1 x, ht]
  have h2 : ∀ y, p.mass y * -bits (prob (condLaw p L (L y)) f (f y)) =
      p.mass y * bits (prob p L (L y)) -
        p.mass y * bits (prob p (fun x => (L x, f x)) (L y, f y)) := by
    intro y
    by_cases hy : p.mass y = 0
    · simp [hy]
    rw [prob_cond p L f hy, bits_div (prob_pos p (fun x => (L x, f x)) hy) (prob_pos p L hy)]
    ring
  rw [Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_sub_distrib, ent_eq, ent_eq]
  ring

/-- Conditioning does not increase entropy. -/
theorem cond_ent_le (p : Law Ω) (L : Ω → β) (f : Ω → γ) :
    ∑ x, p.mass x * ent (condLaw p L (L x)) f ≤ ent p f := by
  have := chain p L f
  have := ent_pair_le p L f
  linarith

/-- Submodularity, `H(K,F,G) + H(K) ≤ H(K,F) + H(K,G)`. -/
theorem ent_submod (p : Law Ω) (k : Ω → β) (f : Ω → γ) (g : Ω → α) :
    ent p (fun x => (k x, f x, g x)) + ent p k ≤
      ent p (fun x => (k x, f x)) + ent p (fun x => (k x, g x)) := by
  rw [chain p k (fun x => (f x, g x)), chain p k f, chain p k g]
  have h : ∀ x, p.mass x * ent (condLaw p k (k x)) (fun x => (f x, g x)) ≤
      p.mass x * ent (condLaw p k (k x)) f + p.mass x * ent (condLaw p k (k x)) g := fun x => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ent_pair_le _ _ _) (p.nonneg x)
  have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h x
  rw [Finset.sum_add_distrib] at this
  linarith

/-- Submodularity in lattice form: `c` is the joint of `a,b` and `d` is a function of each. -/
theorem ent_submod' (p : Law Ω) (a : Ω → α) (b : Ω → β) (c : Ω → γ) (d : Ω → κ)
    (hc : ∀ x y, c x = c y ↔ a x = a y ∧ b x = b y)
    (ha : ∀ x y, a x = a y → d x = d y) (hb : ∀ x y, b x = b y → d x = d y) :
    ent p c + ent p d ≤ ent p a + ent p b := by
  have h := ent_submod p d a b
  rw [ent_congr p (fun x => (d x, a x, b x)) c (fun x y _ _ => by
      simp only [Prod.mk.injEq, hc]; exact ⟨fun h => h.2, fun h => ⟨ha x y h.1, h⟩⟩),
    ent_congr p (fun x => (d x, a x)) a (fun x y _ _ => by
      simp only [Prod.mk.injEq]; exact ⟨fun h => h.2, fun h => ⟨ha x y h, h⟩⟩),
    ent_congr p (fun x => (d x, b x)) b (fun x y _ _ => by
      simp only [Prod.mk.injEq]; exact ⟨fun h => h.2, fun h => ⟨hb x y h, h⟩⟩)] at h
  exact h

/-- A variable constant on the support has zero entropy. -/
theorem ent_eq_zero_of_const (p : Law Ω) (f : Ω → β)
    (h : ∀ x y, p.mass x ≠ 0 → p.mass y ≠ 0 → f x = f y) : ent p f = 0 := by
  rw [ent_congr p f (fun _ => ()) (fun x y hx hy => by simp [h x y hx hy]), ent_const]

/-- A variable with zero entropy is constant on the support. -/
theorem const_of_ent_eq_zero (p : Law Ω) (f : Ω → β) (h0 : ent p f = 0) :
    ∀ x y, p.mass x ≠ 0 → p.mass y ≠ 0 → f x = f y := by
  rw [ent_eq, neg_eq_zero] at h0
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos fun x _ =>
    mul_nonpos_of_nonneg_of_nonpos (p.nonneg x)
      (bits_nonpos (prob_nonneg p f _) (prob_le_one p f _))).mp h0
  intro x y hx hy
  have hp1 : prob p f (f x) = 1 := by
    refine Real.eq_one_of_pos_of_log_eq_zero (prob_pos p f hx) ?_
    have hb := (mul_eq_zero.mp (hterm x (Finset.mem_univ x))).resolve_left hx
    unfold bits at hb
    exact (div_eq_zero_iff.mp hb).resolve_right log_two_pos'.ne'
  by_contra hne
  have hle : ∀ w, (if f x = f w then p.mass w else 0) + (if w = y then p.mass w else 0) ≤
      p.mass w := by
    intro w
    by_cases h1 : w = y
    · subst h1; simp [hne]
    · simp only [h1, ite_false, add_zero]; split_ifs <;> simp [p.nonneg w]
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hle w
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y, p.total] at hsum
  have : 0 < p.mass y := lt_of_le_of_ne (p.nonneg y) (Ne.symm hy)
  simp only [Finset.mem_univ, ite_true] at hsum
  have h2 : prob p f (f x) = ∑ w, (if f x = f w then p.mass w else 0) := rfl
  linarith

/-! ## Laws on a finite abelian group -/

section Group

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Entropic doubling defect `Δ(P) = H(X - X') - H(X)`. -/
@[expose] def defect (P : Law G) : ℝ := differenceEntropy P - quotientEntropy P ⊥

/-- Bridge: the reviewed `quotientEntropy` is the entropy of the coset map. -/
theorem quotientEntropy_eq (P : Law G) (H : AddSubgroup G) :
    quotientEntropy P H = ent P (fun x => (x : G ⧸ H)) := by
  rw [ent_eq]
  simp only [quotientEntropy, cosetMass, prob, QuotientAddGroup.eq, neg_add_eq_sub]

omit [Fintype G] in
/-- Reduction modulo the zero subgroup loses no entropy. -/
theorem ent_mk_bot (μ : Law Ω) (f : Ω → G) :
    ent μ (fun x => (f x : G ⧸ (⊥ : AddSubgroup G))) = ent μ f :=
  ent_congr _ _ _ fun x y _ _ => by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_bot, neg_add_eq_zero]

/-- Quotient entropy of the law of a random variable `f`. -/
theorem quotientEntropy_push (μ : Law Ω) (f : Ω → G) (H : AddSubgroup G) :
    quotientEntropy (Law.map μ f) H = ent μ (fun x => (f x : G ⧸ H)) := by
  rw [quotientEntropy_eq]
  exact (ent_map μ (μ.map f) f (fun _ => rfl) (fun x => (x : G ⧸ H))).symm

end Group

/-- The conditional law on `L = ℓ` lives on that event. -/
theorem cond_supp (p : Law Ω) (L : Ω → β) {ℓ : β} {y : Ω} (hℓ : 0 < prob p L ℓ)
    (h : (condLaw p L ℓ).mass y ≠ 0) : ℓ = L y := by
  rw [cond_mass p L hℓ] at h
  by_contra hne
  simp [hne] at h

section Group

variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Conditional Balog–Szemerédi–Gowers estimate (bsg) for `S = U - V`:
`E_s Δ(U | S = s) ≤ 6 I(U;V) + 4 H(S) - 2 H(U) - 2 H(V)`. -/
theorem bsg (p : Law Ω) (U V S : Ω → G) (hS : ∀ x, S x = U x - V x) :
    ∑ x, p.mass x * defect (Law.map (condLaw p S (S x)) U) ≤
      4 * ent p U + 4 * ent p V - 6 * ent p (fun x => (U x, V x)) + 4 * ent p S := by
  have h := ApproximateDuality.bsg p U V
  rw [show (fun x => U x - V x) = S from (funext hS).symm] at h
  rw [sum_map p (p.map S) S (fun _ => rfl) (fun s => defect ((condLaw p S s).map U))]
  exact h.trans (by linarith)

end Group

/-! ## The estimate (move), linear forms and records -/

section Forms

variable {G : Type} [AddCommGroup G]

/-- The estimate (move): `H(q_B V) + H(U,V) ≤ H(U+V) + H(q_B U) + H(V)`. -/
theorem move (p : Law Ω) (U V : Ω → G) (B : AddSubgroup G) :
    ent p (fun x => (V x : G ⧸ B)) + ent p (fun x => (U x, V x)) ≤
      ent p (fun x => U x + V x) + ent p (fun x => (U x : G ⧸ B)) + ent p V := by
  have hs := ent_submod' p V (fun x => (U x + V x, (U x : G ⧸ B)))
    (fun x => (V x, U x + V x, (U x : G ⧸ B))) (fun x => (V x : G ⧸ B))
    (fun x y => by simp only [Prod.mk.injEq])
    (fun x y h => by rw [h])
    (fun x y h => by
      simp only [Prod.mk.injEq] at h
      have e : ∀ w, (V w : G ⧸ B) = ((U w + V w : G) : G ⧸ B) - (U w : G ⧸ B) := fun w => by
        rw [QuotientAddGroup.mk_add]; abel
      rw [e x, e y, h.1, h.2])
  have h1 := ent_le_of_det p (fun x => (V x, U x + V x, (U x : G ⧸ B))) (fun x => (U x, V x))
    (fun x y _ _ h => by
      simp only [Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.1⟩
      have := h.2.1
      rw [h.1] at this
      exact add_right_cancel this)
  have h2 := ent_pair_le p (fun x => U x + V x) (fun x => (U x : G ⧸ B))
  linarith

variable {q t : ℕ}

/-- In a group killed by `q`, multiples only depend on the residue mod `q`. -/
theorem nsmul_mod (hq : ∀ g : G, q • g = 0) (n : ℕ) (g : G) : (n % q) • g = n • g := by
  conv_rhs => rw [← Nat.mod_add_div n q, add_nsmul, mul_nsmul, hq, nsmul_zero, add_zero]

/-- `T_{z+w} = T_z + T_w`. -/
theorem form_add (hq : ∀ g : G, q • g = 0) (z w : Fin t → Fin q) (y : Fin t → G) :
    form (z + w) y = form z y + form w y := by
  simp only [form, Pi.add_apply, Fin.val_add, nsmul_mod hq, add_nsmul, Finset.sum_add_distrib]

/-- `T_{z-w} = T_z - T_w`. -/
theorem form_sub [NeZero q] (hq : ∀ g : G, q • g = 0) (z w : Fin t → Fin q)
    (y : Fin t → G) : form (z - w) y = form z y - form w y := by
  rw [eq_sub_iff_add_eq, ← form_add hq, sub_add_cancel]

/-- Forms commute with reduction modulo a subgroup. -/
theorem form_mk (B : AddSubgroup G) (z : Fin t → Fin q) (y : Fin t → G) :
    form z (fun i => (y i : G ⧸ B)) = ((form z y : G) : G ⧸ B) := by
  simp only [form, ← QuotientAddGroup.mk'_apply, map_sum, map_nsmul]

/-- A unit coefficient vector picks out one coordinate. -/
theorem form_single (hq : 2 ≤ q) (i : Fin t) (y : Fin t → G) :
    form (fun j => if j = i then (⟨1, by omega⟩ : Fin q) else ⟨0, by omega⟩) y = y i := by
  simp [form, apply_ite Fin.val, ite_smul]

/-- `h ≥ 0`. -/
theorem hpar_nonneg (p : Law Ω) (Y : Ω → Fin t → G) : 0 ≤ hpar q p Y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => ent_nonneg _ _) (by positivity)

/-- Reduction modulo the zero subgroup does not change `h`. -/
theorem hpar_mk_bot (p : Law Ω) (Y : Ω → Fin t → G) :
    hpar q p (fun x i => (Y x i : G ⧸ (⊥ : AddSubgroup G))) = hpar q p Y := by
  simp only [hpar, form_mk, ent_mk_bot]

/-- Record of the subgroup and of each coordinate modulo it. -/
@[expose] def record (B : Ω → AddSubgroup G) (Y : Ω → Fin t → G) (x : Ω) :
    AddSubgroup G × (Fin t → Set G) :=
  (B x, fun i => {g | g - Y x i ∈ B x})

omit [Fintype Ω] in
/-- Two records agree iff the subgroups agree and the tuples agree modulo it. -/
theorem record_eq_iff (B : Ω → AddSubgroup G) (Y : Ω → Fin t → G) (x y : Ω) :
    record B Y x = record B Y y ↔ B x = B y ∧ ∀ i, Y x i - Y y i ∈ B x := by
  simp only [record, Prod.mk.injEq, funext_iff, Set.ext_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun i => ?_⟩
    have := (h i (Y x i)).mp (by simp)
    rwa [← hB] at this
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun i g => ?_⟩
    rw [← hB]
    constructor <;> intro hg
    · simpa using (B x).add_mem hg (h i)
    · simpa using (B x).sub_mem hg (h i)

omit [Fintype Ω] in
/-- Records of lifted subgroups are records of the children in the quotient. -/
theorem record_comap (H : AddSubgroup G) (V : Ω → AddSubgroup (G ⧸ H))
    (Y : Ω → Fin t → G) (x y : Ω) :
    record (fun w => (V w).comap (QuotientAddGroup.mk' H)) Y x =
      record (fun w => (V w).comap (QuotientAddGroup.mk' H)) Y y ↔
    record V (fun w i => (Y w i : G ⧸ H)) x = record V (fun w i => (Y w i : G ⧸ H)) y := by
  rw [record_eq_iff, record_eq_iff,
    (AddSubgroup.comap_injective (QuotientAddGroup.mk'_surjective H)).eq_iff]
  simp [AddSubgroup.mem_comap, QuotientAddGroup.mk_sub]

end Forms

section Size

variable {G : Type} [Fintype G] [AddCommGroup G]

omit [Fintype G] in
/-- The zero subgroup has log-size zero. -/
theorem logSize_bot : logSize (⊥ : AddSubgroup G) = 0 := by
  simp [logSize, bits]

/-- `|π⁻¹ V| = |H| |V|` for `π : G → G/H`. -/
theorem card_comap (H : AddSubgroup G) (V : AddSubgroup (G ⧸ H)) :
    Nat.card (V.comap (QuotientAddGroup.mk' H)) = Nat.card H * Nat.card V := by
  have h1 := AddSubgroup.card_mul_index (V.comap (QuotientAddGroup.mk' H))
  rw [AddSubgroup.index_comap_of_surjective V (QuotientAddGroup.mk'_surjective H),
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H,
    ← AddSubgroup.card_mul_index V] at h1
  have hi : V.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) (by rw [h1]; ring)

/-- Log-sizes add along a lift through a quotient. -/
theorem logSize_comap (H : AddSubgroup G) (V : AddSubgroup (G ⧸ H)) :
    logSize (V.comap (QuotientAddGroup.mk' H)) = logSize H + logSize V := by
  rw [logSize, logSize, logSize, card_comap, Nat.cast_mul]
  exact bits_mul_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)

/-- A quotient is no larger than the group. -/
theorem card_quot_le (H : AddSubgroup G) : Nat.card (G ⧸ H) ≤ Nat.card G := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H]
  exact Nat.le_mul_of_pos_right _ Nat.card_pos

/-- A quotient by a nonzero subgroup is strictly smaller. -/
theorem card_quot_lt (H : AddSubgroup G) (hH : H ≠ ⊥) : Nat.card (G ⧸ H) < Nat.card G := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H]
  have := (AddSubgroup.one_lt_card_iff_ne_bot H).mpr hH
  have : 0 < Nat.card (G ⧸ H) := Nat.card_pos
  nlinarith

end Size

/-! ## One step of the descent -/

section Step

variable {G : Type} [Fintype G] [AddCommGroup G] {q t : ℕ}

/-- There are `q^t` coefficient vectors. -/
theorem sum_const_coef (c : ℝ) : ∑ _z : Fin t → Fin q, c = (q : ℝ) ^ t * c := by
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Averaging: some pair `(v,z)` is at most the mean. -/
theorem exists_pair_le (hq : 0 < q) (f : (Fin t → Fin q) → (Fin t → Fin q) → ℝ) (c : ℝ)
    (h : ∑ v, ∑ z, f v z ≤ (q : ℝ) ^ t * ((q : ℝ) ^ t * c)) : ∃ v z, f v z ≤ c := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  by_contra hne
  simp only [not_exists, not_le] at hne
  have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ =>
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => hne v z
  simp only [sum_const_coef] at this
  linarith

omit [Fintype G] in
/-- `q^t h = Σ_z H(T_z)`. -/
theorem hpar_mul (hq : 0 < q) (μ : Law Ω) (Y : Ω → Fin t → G) :
    (q : ℝ) ^ t * hpar q μ Y = ∑ w : Fin t → Fin q, ent μ (fun y => form w (Y y)) := by
  rw [hpar, mul_div_cancel₀ _ (by positivity)]

omit [Fintype G] in
/-- `H(T_v) ≤ 2h` for every coefficient vector, from `T_v = T_{v+w} - T_w`. -/
theorem ent_form_le [NeZero q] (hq : ∀ g : G, q • g = 0) (p : Law Ω) (Y : Ω → Fin t → G)
    (v : Fin t → Fin q) :
    (q : ℝ) ^ t * ent p (fun x => form v (Y x)) ≤
      2 * ∑ z : Fin t → Fin q, ent p (fun x => form z (Y x)) := by
  have h : ∀ w : Fin t → Fin q, ent p (fun x => form v (Y x)) ≤
      ent p (fun x => form (v + w) (Y x)) + ent p (fun x => form w (Y x)) := fun w =>
    le_trans (ent_le_of_det p (fun x => (form (v + w) (Y x), form w (Y x))) _
      (fun x y _ _ h => by
        simp only [Prod.mk.injEq, form_add hq] at h
        obtain ⟨h1, h2⟩ := h
        rw [h2] at h1
        exact add_right_cancel h1)) (ent_pair_le _ _ _)
  have := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h w
  rw [Finset.sum_add_distrib, sum_const_coef, Fintype.sum_equiv (Equiv.addLeft v) _
    (fun w => ent p (fun x => form w (Y x))) (fun _ => by simp)] at this
  linarith

/-- Mean mutual information `E_{z,w} I(T_z;T_w)`, times `q^(2t)`. -/
@[expose] def jsum (q : ℕ) (p : Law Ω) (Y : Ω → Fin t → G) : ℝ :=
  ∑ z : Fin t → Fin q, ∑ w : Fin t → Fin q, (ent p (fun x => form z (Y x)) +
    ent p (fun x => form w (Y x)) - ent p (fun x => (form z (Y x), form w (Y x))))

/-- Mean conditional mutual information `E_{v,z,w} I(T_z;T_w | T_v)`, times `q^(3t)`. -/
@[expose] def jsum' (q : ℕ) (p : Law Ω) (Y : Ω → Fin t → G) : ℝ :=
  ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ∑ w : Fin t → Fin q,
    (ent p (fun x => (form v (Y x), form z (Y x))) +
      ent p (fun x => (form v (Y x), form w (Y x))) -
      ent p (fun x => (form v (Y x), form z (Y x), form w (Y x))) -
      ent p (fun x => form v (Y x)))

omit [Fintype G] in
/-- Mutual informations are nonnegative. -/
theorem jsum_nonneg (p : Law Ω) (Y : Ω → Fin t → G) : 0 ≤ jsum q p Y :=
  Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ => by
    have := ent_pair_le p (fun x => form z (Y x)) (fun x => form w (Y x))
    linarith

omit [Fintype G] in
/-- Conditional mutual informations are nonnegative. -/
theorem jsum'_nonneg (p : Law Ω) (Y : Ω → Fin t → G) : 0 ≤ jsum' q p Y :=
  Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ => by
    have := ent_submod p (fun x => form v (Y x)) (fun x => form z (Y x))
      (fun x => form w (Y x))
    linarith

/-- The output of one step: a label, a subgroup per label value, and the three estimates
of "Fixing the coefficients". -/
@[expose] def StepOut (q : ℕ) (η δ : ℝ) (p : Law Ω) (Y : Ω → Fin t → G) : Prop :=
  ∃ (β : Type) (L : Ω → β) (B₁ : β → AddSubgroup G),
    linearLabel q Y L ∧ ent p L ≤ 4 * hpar q p Y ∧
    (∑ x, p.mass x * logSize (B₁ (L x))) + (1 + η) * ∑ x, p.mass x *
      hpar q (condLaw p L (L x)) (fun y i => (Y y i : G ⧸ B₁ (L x))) ≤ (1 + η) * hpar q p Y ∧
    ∑ x, p.mass x * hpar q (condLaw p L (L x)) (fun y i => (Y y i : G ⧸ B₁ (L x))) ≤
      (1 - δ) * hpar q p Y

omit [Fintype G] in
/-- The reveal identity: revealing `(T_v,T_z)` leaves mean parameter `h - j - j'`. -/
theorem reveal_identity (p : Law Ω) (Y : Ω → Fin t → G) :
    ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ∑ w : Fin t → Fin q,
      (ent p (fun x => (form v (Y x), form z (Y x), form w (Y x))) -
        ent p (fun x => (form v (Y x), form z (Y x)))) =
    (q : ℝ) ^ t * ((q : ℝ) ^ t * ∑ z : Fin t → Fin q, ent p (fun x => form z (Y x))) -
      (q : ℝ) ^ t * jsum q p Y - jsum' q p Y := by
  rw [jsum, jsum']
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_const_coef, ← Finset.mul_sum]
  ring

omit [Fintype G] in
/-- `H(T_v) ≤ 2h`. -/
theorem ent_form_le_two [NeZero q] (hq : ∀ g : G, q • g = 0) (p : Law Ω)
    (Y : Ω → Fin t → G) (v : Fin t → Fin q) :
    ent p (fun x => form v (Y x)) ≤ 2 * hpar q p Y := by
  have hN : (0 : ℝ) < (q : ℝ) ^ t := by
    have := Nat.pos_of_ne_zero (NeZero.ne q); positivity
  have h1 := ent_form_le hq p Y v
  rw [← hpar_mul (Nat.pos_of_ne_zero (NeZero.ne q))] at h1
  nlinarith

omit [Fintype G] in
/-- Mean parameter after conditioning on `L`, via the chain rule. -/
theorem cond_hpar (hq : 0 < q) (p : Law Ω) (L : Ω → β) (Y : Ω → Fin t → G) :
    (q : ℝ) ^ t * ∑ x, p.mass x * hpar q (condLaw p L (L x)) Y =
      ∑ w : Fin t → Fin q, (ent p (fun x => (L x, form w (Y x))) - ent p L) := by
  rw [Finset.mul_sum]
  have : ∀ x, (q : ℝ) ^ t * (p.mass x * hpar q (condLaw p L (L x)) Y) =
      ∑ w : Fin t → Fin q, p.mass x * ent (condLaw p L (L x)) (fun y => form w (Y y)) :=
    fun x => by rw [mul_left_comm, hpar_mul hq, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [chain p L (fun y => form w (Y y))]
  ring

omit [Fintype G] in
/-- Reveal case: if `j ≥ δh` or `j' ≥ δh`, revealing `(T_v,T_z)` with the zero subgroup
gives the step. -/
theorem step_reveal [NeZero q] (hq : ∀ g : G, q • g = 0) (p : Law Ω) (Y : Ω → Fin t → G)
    (η δ : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hcase : δ * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y)) ≤ jsum q p Y ∨
      δ * ((q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y))) ≤ jsum' q p Y) :
    StepOut q η δ p Y := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hN : (0 : ℝ) < (q : ℝ) ^ t := by positivity
  have hh := hpar_nonneg (q := q) p Y
  have hQ : ∀ v z : Fin t → Fin q, (q : ℝ) ^ t * ∑ x, p.mass x *
      hpar q (condLaw p (fun y => (form v (Y y), form z (Y y))) (form v (Y x), form z (Y x)))
        (fun y i => (Y y i : G ⧸ (⊥ : AddSubgroup G))) =
      ∑ w : Fin t → Fin q, (ent p (fun x => (form v (Y x), form z (Y x), form w (Y x))) -
        ent p (fun x => (form v (Y x), form z (Y x)))) := fun v z => by
    simp only [hpar_mk_bot]
    rw [cond_hpar hq0 p (fun y => (form v (Y y), form z (Y y)))]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ent_congr p (fun x => ((form v (Y x), form z (Y x)), form w (Y x)))
      (fun x => (form v (Y x), form z (Y x), form w (Y x))) (fun x y _ _ => by
        simp [and_assoc])]
  have hsum := reveal_identity (q := q) p Y
  rw [← hpar_mul hq0 p Y] at hsum
  have hJ := jsum_nonneg (q := q) p Y
  have hJ' := jsum'_nonneg (q := q) p Y
  obtain ⟨v, z, hvz⟩ := exists_pair_le hq0 (fun v z => ∑ x, p.mass x *
      hpar q (condLaw p (fun y => (form v (Y y), form z (Y y))) (form v (Y x), form z (Y x)))
        (fun y i => (Y y i : G ⧸ (⊥ : AddSubgroup G)))) ((1 - δ) * hpar q p Y) (by
    have e : ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, (q : ℝ) ^ t * ∑ x, p.mass x *
        hpar q (condLaw p (fun y => (form v (Y y), form z (Y y))) (form v (Y x), form z (Y x)))
          (fun y i => (Y y i : G ⧸ (⊥ : AddSubgroup G))) =
        (q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y)) -
          (q : ℝ) ^ t * jsum q p Y - jsum' q p Y := by simp only [hQ]; exact hsum
    simp only [← Finset.mul_sum] at e
    have hN3 : 0 < (q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * 1)) := by positivity
    have key : (q : ℝ) ^ t * ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ∑ x, p.mass x *
        hpar q (condLaw p (fun y => (form v (Y y), form z (Y y))) (form v (Y x), form z (Y x)))
          (fun y i => (Y y i : G ⧸ (⊥ : AddSubgroup G))) ≤
        (q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * ((1 - δ) * hpar q p Y))) := by
      rw [e]
      rcases hcase with hc | hc <;> nlinarith
    exact le_of_mul_le_mul_left key hN)
  refine ⟨G × G, fun y => (form v (Y y), form z (Y y)), fun _ => ⊥,
    ⟨v, z, fun _ _ => Prod.mk.injEq .. |>.to_iff⟩, ?_, ?_, hvz⟩
  · have h1 := ent_pair_le p (fun y => form v (Y y)) (fun y => form z (Y y))
    have h2 := ent_form_le_two hq p Y v
    have h3 := ent_form_le_two hq p Y z
    linarith
  · simp only [logSize_bot, mul_zero, Finset.sum_const_zero, zero_add]
    have : (1 - δ) * hpar q p Y ≤ hpar q p Y := by nlinarith
    exact mul_le_mul_of_nonneg_left (hvz.trans this) (by linarith)

/-- Right side of (bsg) for `U = T_z`, `V = T_{z-v}` and `S = T_v`. -/
@[expose] def bsgR (p : Law Ω) (Y : Ω → Fin t → G) (v z : Fin t → Fin q) : ℝ :=
  4 * ent p (fun x => form z (Y x)) + 4 * ent p (fun x => form (z - v) (Y x)) -
    6 * ent p (fun x => (form z (Y x), form (z - v) (Y x))) +
    4 * ent p (fun x => form v (Y x))

/-- Conditional entropy terms of (move) for `U = T_z`, `V = T_w`, given `T_v`. -/
@[expose] def moveX (p : Law Ω) (Y : Ω → Fin t → G) (v z w : Fin t → Fin q) : ℝ :=
  ent p (fun x => (form v (Y x), form (z + w) (Y x))) +
    ent p (fun x => (form v (Y x), form w (Y x))) -
    ent p (fun x => (form v (Y x), form z (Y x), form w (Y x))) -
    ent p (fun x => form v (Y x))

/-- (bsg) applied to `U = T_z`, `V = T_{z-v}`, `S = T_v`. -/
theorem bsg_forms [NeZero q] (hq : ∀ g : G, q • g = 0) (p : Law Ω) (Y : Ω → Fin t → G)
    (v z : Fin t → Fin q) :
    ∑ x, p.mass x * defect (Law.map (condLaw p (fun y => form v (Y y)) (form v (Y x)))
      (fun y => form z (Y y))) ≤ bsgR p Y v z := by
  unfold bsgR
  exact bsg p (fun y => form z (Y y)) (fun y => form (z - v) (Y y)) (fun y => form v (Y y))
    (fun x => by rw [form_sub hq]; abel)

omit [Fintype G] in
/-- Summing the (bsg) bounds over `v,z` gives `6j`, times `q^(2t)`. -/
theorem sum_bsgR [NeZero q] (p : Law Ω) (Y : Ω → Fin t → G) :
    ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, bsgR p Y v z = 6 * jsum q p Y := by
  rw [Finset.sum_comm]
  have h : ∀ z : Fin t → Fin q, ∑ v : Fin t → Fin q, bsgR p Y v z =
      4 * ((q : ℝ) ^ t * ent p (fun x => form z (Y x))) +
      8 * ∑ w : Fin t → Fin q, ent p (fun x => form w (Y x)) -
      6 * ∑ w : Fin t → Fin q, ent p (fun x => (form z (Y x), form w (Y x))) := fun z => by
    simp only [bsgR, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_const_coef]
    rw [Fintype.sum_equiv (Equiv.subLeft z) (fun v => ent p (fun x => form (z - v) (Y x)))
      (fun v => ent p (fun x => form v (Y x))) (fun v => by simp),
      Fintype.sum_equiv (Equiv.subLeft z)
      (fun v => ent p (fun x => (form z (Y x), form (z - v) (Y x))))
      (fun w => ent p (fun x => (form z (Y x), form w (Y x)))) (fun v => by simp)]
    ring
  rw [Finset.sum_congr rfl fun z _ => h z]
  simp only [jsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_const_coef]
  ring

omit [Fintype G] in
/-- Summing the (move) terms over `v,z,w` gives `j'`, times `q^(3t)`. -/
theorem sum_moveX [NeZero q] (p : Law Ω) (Y : Ω → Fin t → G) :
    ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ∑ w : Fin t → Fin q, moveX p Y v z w =
      jsum' q p Y := by
  rw [jsum']
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [moveX, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e : ∑ z : Fin t → Fin q, ∑ w : Fin t → Fin q,
      ent p (fun x => (form v (Y x), form (z + w) (Y x))) =
      ∑ z : Fin t → Fin q, ∑ _w : Fin t → Fin q,
      ent p (fun x => (form v (Y x), form z (Y x))) := by
    rw [Finset.sum_congr rfl fun z _ => Fintype.sum_equiv (Equiv.addLeft z)
      (fun w => ent p (fun x => (form v (Y x), form (z + w) (Y x))))
      (fun w => ent p (fun x => (form v (Y x), form w (Y x)))) (fun w => by simp),
      Finset.sum_comm]
  rw [e]

/-- Size bound from (2.1) for the conditional laws of `T_z` given `T_v`. -/
theorem common_size (A : ℝ) (p : Law Ω) (Y : Ω → Fin t → G) (v z : Fin t → Fin q)
    (B : G → AddSubgroup G)
    (hB : ∀ s, logSize (B s) ≤
      quotientEntropy (Law.map (condLaw p (fun x => form v (Y x)) s) (fun x => form z (Y x))) ⊥ +
      A * defect (Law.map (condLaw p (fun x => form v (Y x)) s) (fun x => form z (Y x)))) :
    ∑ x, p.mass x * logSize (B (form v (Y x))) ≤ ent p (fun x => form z (Y x)) +
      A * ∑ x, p.mass x * defect (Law.map (condLaw p (fun y => form v (Y y)) (form v (Y x)))
        (fun y => form z (Y y))) := by
  have h2 := cond_ent_le p (fun y => form v (Y y)) (fun y => form z (Y y))
  calc _ ≤ ∑ x, p.mass x * (ent (condLaw p (fun y => form v (Y y)) (form v (Y x)))
          (fun y => form z (Y y)) + A * defect (Law.map (condLaw p (fun y => form v (Y y))
            (form v (Y x))) (fun y => form z (Y y)))) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
          have := hB (form v (Y x))
          rwa [quotientEntropy_push, ent_mk_bot] at this) (p.nonneg x)
    _ = ∑ x, p.mass x * ent (condLaw p (fun y => form v (Y y)) (form v (Y x)))
          (fun y => form z (Y y)) + A * ∑ x, p.mass x * defect (Law.map (condLaw p
            (fun y => form v (Y y)) (form v (Y x))) (fun y => form z (Y y))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ _ := by linarith

omit [Fintype G] in
/-- The estimate (move) conditional on `T_v`, summed over `w`. -/
theorem common_move [NeZero q] (hq : ∀ g : G, q • g = 0) (p : Law Ω) (Y : Ω → Fin t → G)
    (v z : Fin t → Fin q) (B : G → AddSubgroup G) :
    (q : ℝ) ^ t * ∑ x, p.mass x * hpar q (condLaw p (fun y => form v (Y y)) (form v (Y x)))
      (fun y i => (Y y i : G ⧸ B (form v (Y x)))) ≤
    ∑ w : Fin t → Fin q, (∑ x, p.mass x * ent (condLaw p (fun y => form v (Y y)) (form v (Y x)))
      (fun y => ((form z (Y y) : G) : G ⧸ B (form v (Y x)))) + moveX p Y v z w) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Finset.mul_sum]
  have h1 : ∀ x, (q : ℝ) ^ t * (p.mass x * hpar q (condLaw p (fun y => form v (Y y))
      (form v (Y x))) (fun y i => (Y y i : G ⧸ B (form v (Y x))))) =
      ∑ w : Fin t → Fin q, p.mass x * ent (condLaw p (fun y => form v (Y y)) (form v (Y x)))
        (fun y => ((form w (Y y) : G) : G ⧸ B (form v (Y x)))) := fun x => by
    rw [mul_left_comm, hpar_mul hq0, Finset.mul_sum]
    simp only [form_mk]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  have c1 := chain p (fun y => form v (Y y)) (fun y => form z (Y y) + form w (Y y))
  have c2 := chain p (fun y => form v (Y y)) (fun y => form w (Y y))
  have c3 := chain p (fun y => form v (Y y)) (fun y => (form z (Y y), form w (Y y)))
  simp only [← form_add hq] at c1
  calc _ ≤ ∑ x, p.mass x * (ent (condLaw p (fun y => form v (Y y)) (form v (Y x)))
          (fun y => form (z + w) (Y y)) + ent (condLaw p (fun y => form v (Y y)) (form v (Y x)))
          (fun y => ((form z (Y y) : G) : G ⧸ B (form v (Y x)))) +
          ent (condLaw p (fun y => form v (Y y)) (form v (Y x))) (fun y => form w (Y y)) -
          ent (condLaw p (fun y => form v (Y y)) (form v (Y x)))
            (fun y => (form z (Y y), form w (Y y)))) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
          have := move (condLaw p (fun y => form v (Y y)) (form v (Y x)))
            (fun y => form z (Y y)) (fun y => form w (Y y)) (B (form v (Y x)))
          simp only [← form_add hq] at this
          linarith) (p.nonneg x)
    _ = _ := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        unfold moveX
        linarith

/-- Common-quotient case: if `j, j' ≤ δh`, one Marton subgroup for the law of `T_z` given
`T_v` serves all forms. -/
theorem step_common [NeZero q] (hq : ∀ g : G, q • g = 0) (p : Law Ω) (Y : Ω → Fin t → G)
    (η A : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hA : 1 ≤ A)
    (hM : ∀ P : Law G, ∃ H : AddSubgroup G, quotientEntropy P H ≤ A * defect P ∧
      logSize H ≤ quotientEntropy P ⊥ + A * defect P)
    (hj : jsum q p Y ≤ η / (100 * A) * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y)))
    (hj' : jsum' q p Y ≤
      η / (100 * A) * ((q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y)))) :
    StepOut q η (η / (100 * A)) p Y := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hN : (0 : ℝ) < (q : ℝ) ^ t := by positivity
  have hh := hpar_nonneg (q := q) p Y
  have hS := hpar_mul hq0 p Y
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hAδ : A * (η / (100 * A)) = η / 100 := by field_simp
  choose Bm hBm using fun (v z : Fin t → Fin q) (s : G) =>
    hM (Law.map (condLaw p (fun x => form v (Y x)) s) (fun x => form z (Y x)))
  have hpt : ∀ v z : Fin t → Fin q, (q : ℝ) ^ t * ((∑ x, p.mass x *
      logSize (Bm v z (form v (Y x)))) + 2 * ∑ x, p.mass x * hpar q (condLaw p
        (fun y => form v (Y y)) (form v (Y x))) (fun y i => (Y y i : G ⧸ Bm v z (form v (Y x)))))
      ≤ (q : ℝ) ^ t * ent p (fun x => form z (Y x)) +
        3 * ((q : ℝ) ^ t * (A * bsgR p Y v z)) + 2 * ∑ w, moveX p Y v z w := by
    intro v z
    have h1 := common_size A p Y v z (Bm v z) (fun s => (hBm v z s).2)
    have h3 := common_move hq p Y v z (Bm v z)
    have h4 := bsg_forms hq p Y v z
    have h2 : ∑ x, p.mass x * ent (condLaw p (fun y => form v (Y y)) (form v (Y x)))
        (fun y => ((form z (Y y) : G) : G ⧸ Bm v z (form v (Y x)))) ≤ A * ∑ x, p.mass x *
          defect (Law.map (condLaw p (fun y => form v (Y y)) (form v (Y x)))
            (fun y => form z (Y y))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have := (hBm v z (form v (Y x))).1
      rw [quotientEntropy_push] at this
      nlinarith [p.nonneg x]
    rw [Finset.sum_add_distrib, sum_const_coef] at h3
    have i4 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hN.le hA0)
    nlinarith [mul_le_mul_of_nonneg_left h1 hN.le, mul_le_mul_of_nonneg_left h2 hN.le]
  have hsum : (q : ℝ) ^ t * ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ((∑ x, p.mass x *
      logSize (Bm v z (form v (Y x)))) + 2 * ∑ x, p.mass x * hpar q (condLaw p
        (fun y => form v (Y y)) (form v (Y x))) (fun y i => (Y y i : G ⧸ Bm v z (form v (Y x)))))
      ≤ (q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y)) +
        3 * ((q : ℝ) ^ t * (A * (6 * jsum q p Y))) + 2 * jsum' q p Y := by
    calc _ ≤ ∑ v : Fin t → Fin q, ∑ z : Fin t → Fin q, ((q : ℝ) ^ t *
          ent p (fun x => form z (Y x)) + 3 * ((q : ℝ) ^ t * (A * bsgR p Y v z)) +
          2 * ∑ w, moveX p Y v z w) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun v _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun z _ => hpt v z
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_const_coef, sum_bsgR,
            sum_moveX]
          rw [← hS]
  have k1 : (q : ℝ) ^ t * (A * jsum q p Y) ≤
      η / 100 * ((q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y))) := by
    calc _ ≤ (q : ℝ) ^ t * (A * (η / (100 * A) * ((q : ℝ) ^ t * ((q : ℝ) ^ t *
          hpar q p Y)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hA0) hN.le
      _ = _ := by rw [← hAδ]; ring
  have k2 : jsum' q p Y ≤
      η / 100 * ((q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y))) := by
    refine hj'.trans ?_
    rw [← hAδ]
    have : 0 ≤ η / (100 * A) * ((q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y))) :=
      mul_nonneg (div_nonneg hη.le (by linarith)) (by positivity)
    nlinarith
  obtain ⟨v, z, hvz⟩ := exists_pair_le hq0 (fun v z => (∑ x, p.mass x *
      logSize (Bm v z (form v (Y x)))) + 2 * ∑ x, p.mass x * hpar q (condLaw p
        (fun y => form v (Y y)) (form v (Y x))) (fun y i => (Y y i : G ⧸ Bm v z (form v (Y x)))))
      ((1 + η / 5) * hpar q p Y) (by
    refine le_of_mul_le_mul_left ?_ hN
    nlinarith [hsum, k1, k2])
  have hQ1 : 0 ≤ ∑ x, p.mass x * logSize (Bm v z (form v (Y x))) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (logSize_nonneg _)
  have hQ3 : 0 ≤ ∑ x, p.mass x * hpar q (condLaw p (fun y => form v (Y y)) (form v (Y x)))
      (fun y i => (Y y i : G ⧸ Bm v z (form v (Y x)))) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (hpar_nonneg _ _)
  have hδ : η / (100 * A) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨G, fun y => form v (Y y), Bm v z, ?_, ?_, ?_, ?_⟩
  · refine ⟨v, fun _ => ⟨0, by omega⟩, fun x y => ?_⟩
    simp [form]
  · have := ent_form_le_two hq p Y v
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hη1) hQ3, mul_nonneg hη.le hh]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hδ) hh, mul_nonneg (sub_nonneg.mpr hη1) hh]

/-- One step of the descent: the reveal case or the common-quotient case. -/
theorem step [NeZero q] (hq : ∀ g : G, q • g = 0) (p : Law Ω) (Y : Ω → Fin t → G)
    (η A : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hA : 1 ≤ A)
    (hM : ∀ P : Law G, ∃ H : AddSubgroup G, quotientEntropy P H ≤ A * defect P ∧
      logSize H ≤ quotientEntropy P ⊥ + A * defect P) :
    StepOut q η (η / (100 * A)) p Y := by
  by_cases hc : η / (100 * A) * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y)) ≤ jsum q p Y ∨
      η / (100 * A) * ((q : ℝ) ^ t * ((q : ℝ) ^ t * ((q : ℝ) ^ t * hpar q p Y))) ≤ jsum' q p Y
  · exact step_reveal hq p Y η _ hη.le (div_nonneg hη.le (by linarith)) hc
  · simp only [not_or, not_le] at hc
    exact step_common hq p Y η A hη hη1 hA hM hc.1.le hc.2.le

end Step

/-! ## The descent on a finite tree -/

section Descent

/-- Support size with slack, plus group order; it decreases strictly along the descent. -/
def weight (p : Law Ω) (G : Type) : ℕ :=
  (Finset.univ.filter fun x => p.mass x ≠ 0).card * (Nat.card G + 1) + Nat.card G

/-- The support of a conditional law lies in the support of `p`. -/
theorem cond_ne_zero (p : Law Ω) (L : Ω → β) (ℓ : β) {y : Ω}
    (hy : (condLaw p L ℓ).mass y ≠ 0) : p.mass y ≠ 0 := by
  by_cases h : 0 < prob p L ℓ
  · rw [cond_mass p L h] at hy
    intro h0
    simp [h0] at hy
  · rw [prob_eq_pmass] at h
    simpa [condLaw, h] using hy

/-- Conditioning on an almost sure event does nothing. -/
theorem cond_eq_self (p : Law Ω) (L : Ω → β) (ℓ : β)
    (hall : ∀ y, p.mass y ≠ 0 → L y = ℓ) : condLaw p L ℓ = p := by
  have e : ∀ y, (if ℓ = L y then p.mass y else 0) = p.mass y := fun y => by
    by_cases hy : p.mass y = 0
    · simp [hy]
    · simp [(hall y hy).symm]
  have hP : prob p L ℓ = 1 := by rw [prob, ← p.total]; exact Finset.sum_congr rfl fun y _ => e y
  refine Law.ext fun y => ?_
  rw [cond_mass p L (by rw [hP]; norm_num), hP, div_one]
  exact e y

/-- Children have smaller weight: the support shrinks, or the label is constant and the
group is replaced by a proper quotient. -/
theorem weight_lt {G : Type} [Fintype G] [AddCommGroup G] (p : Law Ω) (L : Ω → β) (ℓ : β)
    (H : AddSubgroup G) (hx : ∃ x, p.mass x ≠ 0 ∧ L x = ℓ)
    (hne : (∀ y, p.mass y ≠ 0 → L y = ℓ) → H ≠ ⊥) :
    weight (condLaw p L ℓ) (G ⧸ H) < weight p G := by
  obtain ⟨x, hx, rfl⟩ := hx
  have hsub : (Finset.univ.filter fun y => (condLaw p L (L x)).mass y ≠ 0) ⊆
      Finset.univ.filter fun y => p.mass y ≠ 0 := fun y hy => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact cond_ne_zero p L _ hy
  have hg := card_quot_le H
  unfold weight
  by_cases hall : ∀ y, p.mass y ≠ 0 → L y = L x
  · have := card_quot_lt H (hne hall)
    have := Finset.card_le_card hsub
    nlinarith
  · simp only [not_forall] at hall
    obtain ⟨y, hy, hLy⟩ := hall
    have hss : (Finset.univ.filter fun y => (condLaw p L (L x)).mass y ≠ 0) ⊂
        Finset.univ.filter fun y => p.mass y ≠ 0 := by
      refine Finset.ssubset_iff_of_subset hsub |>.mpr ⟨y, by simp [hy], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      rw [cond_mass p L (prob_pos p L hx)]
      simp [Ne.symm hLy]
    have := Finset.card_lt_card hss
    nlinarith

end Descent

end Tuple

end ApproximateDuality
