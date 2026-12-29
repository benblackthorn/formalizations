module

public import BHGeometricProofs
public import BHPrimeProofs

/-! Concrete inputs to the chart, tensor and secant assertions. -/

public section

namespace BHExamples.Branches

open BHPrintedPair.P8 (base)
open BHT10Inversion (seed)
open BHT11Amplify (gap rational product)
open BHRowChart (Immersion Intersection Speeds)
open Butson.Secant (realCount rationalCount m b)

/-- Use the order-ten inversion matrix for the outer rows of the order-six chart. -/
theorem outer_ten :
    ∃ F, BHKarlsson.Chart false F ∧ Immersion (seed 5) F ∧
      Intersection (seed 5) ∧ Speeds (seed 5) F := by
  obtain ⟨F, chart, rows⟩ := BHGeometry.families_verified.2
  exact ⟨F, chart, rows (seed 5) BHPrime.borders_verified.2.1⟩

/-- Both factors have positive gaps. The same order-six seed tests the square bound. -/
theorem two_factors_and_square :
    gap (product (seed 5) base) ≥ rational (seed 5) * 3 + rational base * 5 ∧
    gap (BHT1TensorStatement.power base 2) ≥ 2 * rational base * 3 := by
  obtain ⟨h₆, _, g₆⟩ := BHGeometry.level_verified.2.2.2.2.2.1
  obtain ⟨h₁₀, _, _, g₁₀, _⟩ := BHPrime.borders_verified.2
  have factors := BHPrime.amplification_verified.1 (seed 5) base h₁₀ h₆
  have square := BHPrime.amplification_verified.2 base h₆ 2
  rw [g₆, g₁₀] at factors
  rw [g₆, show 2 - 1 = (1 : ℕ) by decide, pow_one] at square
  exact ⟨factors, square⟩

attribute [local instance] Butson.Secant.sevenPrime

/-- Every secant of the reflection has slope minus one. Its two counts agree. -/
theorem reflected_seven :
    let π := Equiv.subLeft (1 : ZMod 7)
    (∃ a b : ZMod 7, a ≠ 0 ∧ ∀ x, π x = a * x + b) ∧
      realCount π = rationalCount π ∧ m π 1 = b π 1 - 1 := by
  let π := Equiv.subLeft (1 : ZMod 7)
  have odd : Odd 7 := ⟨3, rfl⟩
  have affine := BHPrime.rigidity_verified.1 7 odd π
    ⟨quadraticChar (ZMod 7) (-1), by
      intro x y h
      have slope : (π x - π y) / (x - y) = -1 := by
        apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
        change (1 - x) - (1 - y) = -1 * (x - y)
        ring
      rw [slope]⟩
  have counts := BHPrime.rigidity_verified.2 7 odd π
  have equality := counts.2.2.2.mpr affine
  exact ⟨affine, equality, (counts.2.2.1 equality 1).1⟩

end BHExamples.Branches
