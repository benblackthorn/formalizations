module

public import RFT41C14LiteralPositive
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section

noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
open scoped BigOperators Classical

theorem order14_product_one :
    let J : Ideal (MvPolynomial (ZMod 14) ℂ) := Ideal.span
      {f : MvPolynomial (ZMod 14) ℂ | f = (∏ i : ZMod 14, MvPolynomial.X i) - 1 ∨
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ 13 ∧
          f = ∑ i : ZMod 14, ∏ a ∈ Finset.range k, MvPolynomial.X (i + (a : ZMod 14))}
    Module.Finite ℂ (MvPolynomial (ZMod 14) ℂ ⧸ J) ∧
    Module.finrank ℂ (MvPolynomial (ZMod 14) ℂ ⧸ J) = 8464344 := by
  exact cyclicRows14_length (Complex.isPrimitiveRoot_exp 14 (by decide))

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
end
