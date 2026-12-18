module

public import ConductorDescent.Applications.TripleRecord

/-!
# Checks of all ternary records

Recompute both sizes and every directed skew. Verify the
normal form of the smallest part, and check the range of
both the role and the proposed dilation.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

theorem data_check : legalSizes = DigitCheck.mask rows ∧
    (Plane.anyBit (fun j => left j &&& right j) 29 = 0) ∧
    (walk 29 left id 29 0 &&& DigitCheck.mask rows = DigitCheck.mask rows) ∧
    smaller left = 0 ∧ field 58 &&& field 59 = 0 ∧
    Plane.anyBit (fun k => agrees (k + 1) 4) 14 = DigitCheck.mask rows := by decide +kernel

theorem balance_check : unbalanced = 0 := by decide +kernel

end ConductorDescent.Triples
