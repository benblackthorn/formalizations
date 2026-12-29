module

public import Cyc22DigitsLabelCentralFlatQuartic
public import Cyc22PaleyBandSevenParityActual

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold (five_coeff)

/-- Lower coefficient list in increasing order of degree. -/
@[expose] def low (a b c d e : F) : ℕ → F
  | 0 => e
  | 1 => d
  | 2 => c
  | 3 => b
  | 4 => a
  | _ => 0

theorem quartic_zero {S : Keys} (hc : S.card = 5) (a b c d e : F)
    (h : ∀ x ∈ S, a*x^4+b*x^3+c*x^2+d*x+e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have ht := five_coeff hc (low a b c d e) (by
    intro x hx
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,low]
    linear_combination h x hx)
  exact ⟨ht 4 (by decide),ht 3 (by decide),ht 2 (by decide),ht 1 (by decide),
    ht 0 (by decide)⟩

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
