module

public import ConductorDescent.Applications.UnequalCoefficients

/-!
# Shifting indicator fields around the cycle

At each site the two incidence functions are read at opposite
shifts. Their difference is the coefficient of a sign.
-/

public section

namespace ConductorDescent.SparseRows

open DigitCheck

open Triples

/-- The signed contribution to one lag before restriction to the free sites. -/
@[expose]
def localRow (A B : ℕ → ℕ) (t i : ℕ) : Lanes :=
  ⟨Unequal.factor A B (t + 1) i, 0, Unequal.moved B (t + 1) i⟩

theorem local_bit {t : ℕ} (ht : t < 28) (A B : ℕ → ℕ) (i p : ℕ) :
    (localRow A B t i).atBit p =
      Unequal.entry (read A p) (read B p) (t + 1 : ℕ) i := by
  rw [localRow, Lanes.atBit, Nat.zero_testBit]
  exact Unequal.factor_value A B p i (by omega)

end ConductorDescent.SparseRows
