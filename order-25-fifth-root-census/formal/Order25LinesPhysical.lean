module

public import Order25LinesStatement
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Prod

/-! Define the row translation property and normalize the associated exponent table. -/

public section

namespace LegendrePairs.Order25.Lines

open scoped ComplexConjugate

/-- A complex matrix of order 25 with rows and columns indexed by field pairs. -/
abbrev Square := Axis → Axis → ℂ
/-- A matrix of exponents modulo five on the same two copies of the plane. -/
abbrev Expo := Axis → Axis → F

/-- Every entry of the multiplier has unit modulus. -/
@[expose]
def UnitGain (a : Axis → ℂ) : Prop := ∀ i, a i * conj (a i) = 1

/-- The complex row inner products are 25 on the diagonal and zero elsewhere. -/
@[expose]
def Gram (H : Square) : Prop :=
  ∀ i t, (∑ j, H i j * conj (H t j)) = if i=t then 25 else 0

/-- A matrix of fifth roots of unity with row Gram matrix 25 times the identity. -/
@[expose]
def Butson (H : Square) : Prop := (∀ i j, H i j ^ 5 = 1) ∧ Gram H

/-- The phase multiplier permutes projective rows. Neither collection
    of unit phases supplied here has to use the fifth alphabet. -/
@[expose]
def RowArm (H : Square) : Prop :=
  ∃ (T : Equiv.Perm Axis) (a v : Axis → ℂ), UnitGain a ∧ UnitGain v ∧
    (∃ j k, v j ≠ v k) ∧ ∀ i j, H (T i) j = H i j * a i * v j

/-- Independent row and column permutations with arbitrary unit phases carry H to G. -/
@[expose]
def PhysicalOrd (H G : Square) : Prop :=
  ∃ (R S : Equiv.Perm Axis) (a b : Axis → ℂ), UnitGain a ∧ UnitGain b ∧
    ∀ i j, G i j = H (R i) (S j) * a i * b j

/-- Subtract the first column of exponents so that every row vanishes at the origin. -/
@[expose]
def normal (X : Expo) : Expo := fun i j => X i j - X i (0,0)

end LegendrePairs.Order25.Lines
