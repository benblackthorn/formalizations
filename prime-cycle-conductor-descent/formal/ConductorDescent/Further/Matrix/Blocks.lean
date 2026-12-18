module

public import ConductorDescent.Further.Matrix.Mono
public import Mathlib.Data.Fintype.Sum

/-!
# Products of single-block determinants

A nonzero permutation term assigns the rows to the two column blocks.
Reorder the rows accordingly. The two diagonal blocks then have the
claimed numbers of rows that can cost two.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- All entries of a row in the opposite block are zero. -/
@[expose]
def Separates (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) (s : Finset (ι ⊕ κ)) : Prop :=
  (∀ i ∈ s, ∀ j, A i (.inr j) = 0) ∧ (∀ i ∉ s, ∀ j, A i (.inl j) = 0)

private theorem matching {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} {s : Finset (ι ⊕ κ)}
    (sep : Separates A s) (nz : A.det ≠ 0) :
    ∃ σ : Equiv.Perm (ι ⊕ κ), (∀ i, σ (.inl i) ∈ s) ∧ ∀ i, σ (.inr i) ∉ s := by
  rw [det_apply'] at nz
  obtain ⟨σ, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have every (i : ι ⊕ κ) : A (σ i) i ≠ 0 := by
    intro e
    exact h (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) e))
  exact ⟨σ, fun i => of_not_not (fun hi => every _ (sep.2 _ hi i)),
    fun i hi => every _ (sep.1 _ hi i)⟩

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
private theorem left_size {s : Finset (ι ⊕ κ)} (σ : Equiv.Perm (ι ⊕ κ))
    (hl : ∀ i, σ (.inl i) ∈ s) (hr : ∀ i, σ (.inr i) ∉ s) : s.card = Fintype.card ι := by
  symm
  refine Finset.card_bij (s := Finset.univ) (fun i _ => σ (.inl i)) (fun i _ => hl i)
    (fun _ _ _ _ eq => Sum.inl.inj (σ.injective eq)) ?_
  intro j hj
  obtain ⟨i | i, rfl⟩ := σ.surjective j
  · exact ⟨i, Finset.mem_univ i, rfl⟩
  exact (hr i hj).elim

omit [Fintype ι] [Fintype κ] in
private theorem small_block {τ : Type} [Fintype τ] [DecidableEq τ]
    (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) (e r : τ → ι ⊕ κ)
    (inj : Function.Injective r) (s : Finset (ι ⊕ κ))
    (rows : ∀ i, RowCost (r i ∈ s) (A (r i) ∘ e)) :
    |(A.submatrix r e).det| ≤ 2 ^ s.card := by
  let t := Finset.univ.filter fun i => r i ∈ s
  have bound : t.card ≤ s.card :=
    Finset.card_le_card_of_injOn r (fun _ hi => (Finset.mem_filter.mp hi).2) inj.injOn
  refine (mono_bound t _ ?_).trans (pow_le_pow_right₀ (by decide) bound)
  intro i
  change RowCost (i ∈ t) (A (r i) ∘ e)
  simpa [t] using rows i

/-- A nonzero determinant has a product representation, allowing either sign. -/
theorem block_product (A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    (s a b : Finset (ι ⊕ κ)) (sep : Separates A s)
    (left : ∀ i ∈ s, RowCost (i ∈ a) (A i ∘ Sum.inl))
    (right : ∀ i ∉ s, RowCost (i ∈ b) (A i ∘ Sum.inr))
    (nz : A.det ≠ 0) :
    s.card = Fintype.card ι ∧
      ∃ u v : ℤ, |u| ≤ 2 ^ a.card ∧ |v| ≤ 2 ^ b.card ∧ |A.det| = |u| * |v| := by
  obtain ⟨σ, hl, hr⟩ := matching sep nz
  let L := A.submatrix (σ ∘ Sum.inl) Sum.inl
  let R := A.submatrix (σ ∘ Sum.inr) Sum.inr
  refine ⟨left_size σ hl hr, L.det, R.det,
    small_block A _ _ (σ.injective.comp Sum.inl_injective) a (fun i => left _ (hl i)),
    small_block A _ _ (σ.injective.comp Sum.inr_injective) b (fun i => right _ (hr i)), ?_⟩
  have split : A.submatrix σ id = fromBlocks L 0 0 R := by
    ext (i | i) (j | j)
    · rfl
    · exact sep.1 _ (hl i) j
    · exact sep.2 _ (hr i) j
    · rfl
  have det := congrArg Matrix.det split
  rw [det_permute, det_fromBlocks_zero₂₁] at det
  rw [← abs_mul, ← det, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end ConductorDescent.Further.Minors
