module

import Mathlib.NumberTheory.Primorial
public import RFT31TernaryStatement
public import RFT31T39ReaderStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MateRange

open CongruenceTorus CongruenceTorus.Indexed

/-- Both fixed rows of every ternary pair up to length 44 give finite torsion
mate sets. Each such mate at length at least two has a single exponent valid
on all coordinates. Every named ninth-root class has finite complex fibres. -/
@[expose] def conclusion : Prop :=
  Ternary.ternaryBullet ∧
    (∀ (n : ℕ) [NeZero n], 1 < n → n ≤ 44 →
      ∀ A B : ZMod n → ℂ, (∀ j, A j ^ 3 = 1) → (∀ j, B j ^ 3 = 1) →
        (∀ h : ZMod n, h ≠ 0 → lag A h + lag B h = -2) →
          ∀ x ∈ mateFibre A, ∃ r : ℕ, 0 < r ∧ r ≤ 2 ^ (n - 1) ∧
            ∀ j, x j ^ (primorial (2 * n) * r) = 1) ∧
    T39Reader.allNamed

end Legendre.Kary.Signed.Laurent.FourierNewton.MateRange
