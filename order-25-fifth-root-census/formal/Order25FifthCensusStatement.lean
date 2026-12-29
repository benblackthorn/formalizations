module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! Define the two equivalence relations and state the census and symmetry conclusions. -/

public section

namespace LegendrePairs.Order25.FifthCensus

open scoped ComplexConjugate

/-- The plane over the field of five elements indexes both rows and columns. -/
abbrev Axis := ZMod 5 × ZMod 5
/-- A complex table of order 25 with both axes labelled by the plane. -/
abbrev Square := Axis → Axis → ℂ

/-- Transpose the table without conjugating its entries. -/
@[expose]
def turn (H : Square) : Square := fun i j => H j i

/-- Each multiplier has absolute value one. -/
@[expose]
def unitGain (a : Axis → ℂ) : Prop := ∀ i, a i * conj (a i) = 1

/-- The entries are fifth roots of unity and the row Gram matrix is 25 times the identity. -/
@[expose]
def butson (H : Square) : Prop :=
  (∀ i j, H i j ^ 5 = 1) ∧
  ∀ i k, (∑ j, H i j * conj (H k j)) = if i=k then 25 else 0

/-- A nonconstant coordinate multiplier permutes the projective rows. -/
@[expose]
def translates (H : Square) : Prop :=
  ∃ (p : Equiv.Perm Axis) (a v : Axis → ℂ), unitGain a ∧ unitGain v ∧
    (∃ j k, v j ≠ v k) ∧ ∀ i j, H (p i) j = H i j * a i * v j

/-- Independent row and column permutations and unit phases only. -/
@[expose]
def ordinary (H K : Square) : Prop :=
  ∃ (r c : Equiv.Perm Axis) (a b : Axis → ℂ), unitGain a ∧ unitGain b ∧
    ∀ i j, K i j = H (r i) (c j) * a i * b j

/-- A fifth-root Hadamard matrix with a nonzero projective row translation. -/
@[expose]
def row (H : Square) : Prop := butson H ∧ translates H
/-- A fifth-root Hadamard matrix with a nonzero projective column translation. -/
@[expose]
def column (H : Square) : Prop := butson H ∧ translates (turn H)
/-- Both projective translation kernels of this fifth-root Hadamard matrix are nontrivial. -/
@[expose]
def both (H : Square) : Prop := row H ∧ translates (turn H)
/-- Only the row kernel of this fifth-root Hadamard matrix admits a nonzero translation. -/
@[expose]
def rowOnly (H : Square) : Prop := row H ∧ ¬translates (turn H)
/-- At least one projective kernel of this fifth-root Hadamard matrix is nontrivial. -/
@[expose]
def eligible (H : Square) : Prop := butson H ∧ (translates H ∨ translates (turn H))
/-- The ordinary class belongs to the census and is fixed by transpose. -/
@[expose]
def stationary (H : Square) : Prop := eligible H ∧ ordinary (turn H) H

/-- Both cells are predicates on exactly the same labelled matrices. -/
@[expose]
def ordinaryCell (H K : Square) : Prop := eligible K ∧ ordinary H K

/-- The census cell of H after adjoining its transpose to the ordinary class. -/
@[expose]
def enlargedCell (H K : Square) : Prop :=
  eligible K ∧ (ordinary H K ∨ ordinary (turn H) K)

/-- Count distinct cells, not matrix representatives or a supplied list. -/
abbrev Catalogue (P : Square → Prop) (cell : Square → Square → Prop) :=
  {C : Square → Prop // ∃ H : Square, P H ∧ cell H = C}

/-- The ordinary and extended counts and the symmetry criterion for an ordinary class. -/
@[expose]
def claim : Prop :=
  Nat.card (Catalogue rowOnly ordinaryCell) = 278505 ∧
  Nat.card (Catalogue row ordinaryCell) = 284041 ∧
  Nat.card (Catalogue column ordinaryCell) = 284041 ∧
  Nat.card (Catalogue both ordinaryCell) = 5536 ∧
  Nat.card (Catalogue eligible ordinaryCell) = 562546 ∧
  Nat.card (Catalogue stationary ordinaryCell) = 820 ∧
  Nat.card (Catalogue eligible enlargedCell) = 281683 ∧
  ∀ H : Square, eligible H →
    (ordinary (turn H) H ↔
      ∃ K : Square, eligible K ∧ ordinary H K ∧ ∀ i j, K i j = K j i)

end LegendrePairs.Order25.FifthCensus
