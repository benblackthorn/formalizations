module

public import Mathlib.NumberTheory.Primorial
public import RFT31RangeStatement
import RFT31WholeResult
import RFT31T39ReaderResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MateRange

open CongruenceTorus CongruenceTorus.Indexed

/-- The torsion bound concerns all inputs, and the fibre assertion includes key nine. -/
theorem full_range :
  Ternary.ternaryBullet ∧
    (∀ (n : ℕ) [NeZero n], 1 < n → n ≤ 44 →
      ∀ A B : ZMod n → ℂ, (∀ j, A j ^ 3 = 1) → (∀ j, B j ^ 3 = 1) →
        (∀ h : ZMod n, h ≠ 0 → lag A h + lag B h = -2) →
          ∀ x ∈ mateFibre A, ∃ r : ℕ, 0 < r ∧ r ≤ 2 ^ (n - 1) ∧
            ∀ j, x j ^ (primorial (2 * n) * r) = 1) ∧
    T39Reader.allNamed :=
  ⟨Ternary.all_ternary.1, Ternary.ternary_exponent, T39Reader.fullNamedNinth⟩

/-- The two improvements to the literal sublists in the fixed-row theorem. -/
theorem fixed_row_range : conclusion := full_range

end Legendre.Kary.Signed.Laurent.FourierNewton.MateRange
