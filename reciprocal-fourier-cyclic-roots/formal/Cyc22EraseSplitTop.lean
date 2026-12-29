module

public import Cyc22EraseSplitPower

public section

/- A polynomial of degree 11 vanishing on F_11 can have a nonzero
   leading term. Test only coefficients 10 down to 5 by multiplying
   by powers 0,…,5 and summing on the original eleven field keys. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad

theorem top_six (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : F)
    (zero : ∀ x : F,
      c0*x^0 + c1*x^1 + c2*x^2 + c3*x^3 + c4*x^4 + c5*x^5 +
        c6*x^6 + c7*x^7 + c8*x^8 + c9*x^9 + c10*x^10 + c11*x^11 = 0) :
    c10 = 0 ∧ c9 = 0 ∧ c8 = 0 ∧ c7 = 0 ∧ c6 = 0 ∧ c5 = 0 := by
  have test (r : ℕ) (hr : r ≤ 5) :
      c0 * (if 0+r = 10 then (-1:F) else 0) +
      c1 * (if 1+r = 10 then (-1:F) else 0) +
      c2 * (if 2+r = 10 then (-1:F) else 0) +
      c3 * (if 3+r = 10 then (-1:F) else 0) +
      c4 * (if 4+r = 10 then (-1:F) else 0) +
      c5 * (if 5+r = 10 then (-1:F) else 0) +
      c6 * (if 6+r = 10 then (-1:F) else 0) +
      c7 * (if 7+r = 10 then (-1:F) else 0) +
      c8 * (if 8+r = 10 then (-1:F) else 0) +
      c9 * (if 9+r = 10 then (-1:F) else 0) +
      c10 * (if 10+r = 10 then (-1:F) else 0) +
      c11 * (if 11+r = 10 then (-1:F) else 0) = 0 := by
    have g (i : ℕ) (hi : i ≤ 11) := through (i+r) (Nat.add_le_add hi hr)
    have z : (∑ x : F,
        (c0*x^0 + c1*x^1 + c2*x^2 + c3*x^3 + c4*x^4 + c5*x^5 +
          c6*x^6 + c7*x^7 + c8*x^8 + c9*x^9 + c10*x^10 + c11*x^11) * x^r) = 0 := by
      simp only [zero,zero_mul,Finset.sum_const_zero]
    simpa only [add_mul,mul_assoc,← pow_add,Finset.sum_add_distrib,← Finset.mul_sum,
      g 0 (by decide),g 1 (by decide),g 2 (by decide),g 3 (by decide),
      g 4 (by decide),g 5 (by decide),g 6 (by decide),g 7 (by decide),
      g 8 (by decide),g 9 (by decide),g 10 (by decide),g 11 (by decide)] using z
  exact ⟨by simpa using test 0 (by decide),
    by simpa using test 1 (by decide),
    by simpa using test 2 (by decide),
    by simpa using test 3 (by decide),
    by simpa using test 4 (by decide),
    by simpa using test 5 (by decide)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
