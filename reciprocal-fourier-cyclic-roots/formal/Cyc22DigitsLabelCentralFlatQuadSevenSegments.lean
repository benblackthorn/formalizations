module

public import Cyc22DigitsLabelCentralFlatQuadSevenPanel

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

theorem open_sum0 (f : ℕ → F) :
    (∑ i ∈ Finset.range (0+1), f i) = f 0 :=
  Finset.sum_range_one f

theorem open_sum1 (f : ℕ → F) :
    (∑ i ∈ Finset.range (1+1), f i) = f 0 + f 1 := by
  rw [Finset.sum_range_succ]
  exact congrArg (· + f 1) (open_sum0 f)

theorem open_sum2 (f : ℕ → F) :
    (∑ i ∈ Finset.range (2+1), f i) = f 0 + f 1 + f 2 := by
  rw [Finset.sum_range_succ]
  exact congrArg (· + f 2) (open_sum1 f)

theorem open_sum3 (f : ℕ → F) :
    (∑ i ∈ Finset.range (3+1), f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [Finset.sum_range_succ]
  exact congrArg (· + f 3) (open_sum2 f)

theorem open_sum4 (f : ℕ → F) :
    (∑ i ∈ Finset.range (4+1), f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_range_succ]
  exact congrArg (· + f 4) (open_sum3 f)

theorem open_sum5 (f : ℕ → F) :
    (∑ i ∈ Finset.range (5+1), f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Finset.sum_range_succ]
  exact congrArg (· + f 5) (open_sum4 f)

theorem open_sum6 (f : ℕ → F) :
    (∑ i ∈ Finset.range (6+1), f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Finset.sum_range_succ]
  exact congrArg (· + f 6) (open_sum5 f)

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
