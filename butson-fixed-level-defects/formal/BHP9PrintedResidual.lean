module

public import BHP9PrintedArray
public import BHP9PrintedLink
public import BHP9FreshData
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHP9FreshRoot

public section

noncomputable section
namespace BHP9.Printed
open scoped ComplexConjugate

/-- Row map from the displayed order to the paired block order. -/
def R₀ : Site → Site := line 0 1 3 4 5 2
/-- Inverse row map from the block presentation to the displayed matrix. -/
def R₁ : Site → Site := line 0 1 5 2 3 4
/-- Column map from the displayed order to the paired block order. -/
def C₀ : Site → Site := line 2 3 0 4 5 1
/-- Inverse column map from the block presentation to the displayed matrix. -/
def C₁ : Site → Site := line 2 5 0 1 3 4

/-- Row permutation connecting the two seed presentations. -/
def row : Equiv.Perm Site :=
  ⟨R₀, R₁, (show ∀ i : Site, R₁ (R₀ i) = i by decide),
    (show ∀ i : Site, R₀ (R₁ i) = i by decide)⟩

/-- Column permutation connecting the two seed presentations. -/
def column : Equiv.Perm Site :=
  ⟨C₀, C₁, (show ∀ i : Site, C₁ (C₀ i) = i by decide),
    (show ∀ i : Site, C₀ (C₁ i) = i by decide)⟩

/-- Row exponents added to the permuted block presentation. -/
def addRow : Site → ℕ := line 0 0 0 4 10 3
/-- Column exponents added to the permuted block presentation. -/
def addCol : Site → ℕ := line 9 3 0 9 9 9

theorem residual : ∀ i j : Site,
    (addRow i + addCol j + Fresh.digit (R₀ i) (C₀ j)) % 12 = digit i j := by
  decide

theorem primitive : IsPrimitiveRoot root 12 := Fresh.primitive

theorem unit (n : ℕ) : root ^ n * conj (root ^ n) = 1 := by
  rw [map_pow, ← mul_pow, Complex.mul_conj',
    Complex.norm_eq_one_of_pow_eq_one primitive.pow_eq_one (by decide : 12 ≠ 0)]
  simp

theorem reduce (k : ℕ) : root ^ (k % 12) = root ^ k := by
  calc
    _ = root ^ (k % 12) * root ^ (12 * (k / 12)) := by
      rw [pow_mul, primitive.pow_eq_one, one_pow, mul_one]
    _ = _ := by rw [← pow_add, Nat.mod_add_div]

/-- Explicit phase equivalence between the displayed matrix and the paired block presentation. -/
def original : Link H Fresh.H where
  R := row
  C := column
  L := fun i => root ^ addRow i
  T := fun j => root ^ addCol j
  left := fun i => unit (addRow i)
  right := fun j => unit (addCol j)
  entry := by
    intro i j
    change root ^ digit i j =
      root ^ addRow i * root ^ addCol j * root ^ Fresh.digit (R₀ i) (C₀ j)
    rw [← residual i j, reduce, ← pow_add, ← pow_add]

end BHP9.Printed
end
