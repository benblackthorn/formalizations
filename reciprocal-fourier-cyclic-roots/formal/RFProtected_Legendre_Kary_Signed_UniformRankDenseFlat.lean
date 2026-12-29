module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/-! Nonempty proper indecomposable subsets of a uniform rank function are
singletons. No arrangement geometry is used. -/

open scoped BigOperators

namespace Legendre.Kary.Signed.Laurent.FourierNewton

variable {ι : Type*} [DecidableEq ι]

/-- Adjoining any outside label strictly increases the rank. -/
@[expose] def IsLabelRankFlat (rank : Finset ι → ℕ) (s : Finset ι) : Prop :=
  ∀ i, i ∉ s → rank s < rank (insert i s)

/-- No nonempty disjoint bipartition has additive rank. -/
@[expose] def IsRankIndecomposable (rank : Finset ι → ℕ) (s : Finset ι) : Prop :=
  ¬ ∃ a b : Finset ι, a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧
    a ∪ b = s ∧ rank s = rank a + rank b

/-- Nonempty indecomposable flat of rank below the prescribed dimension. -/
structure IsDenseProperRankFlat (rank : Finset ι → ℕ) (d : ℕ) (s : Finset ι) : Prop where
  nonempty : s.Nonempty
  flat : IsLabelRankFlat rank s
  proper : rank s < d
  indecomposable : IsRankIndecomposable rank s

end Legendre.Kary.Signed.Laurent.FourierNewton

end
