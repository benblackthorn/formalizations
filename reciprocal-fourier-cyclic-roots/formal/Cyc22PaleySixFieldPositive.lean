module

public import Cyc22PaleySixFieldStats
public import Cyc22PaleySixFieldNecessary

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem labelled_positive (q : C22ProjectiveRoot) (t : RowLabel × ColLabel) :
    label t ∈ positiveSites q 6 7 := by
  rcases t with ⟨r,s⟩
  change (rowMask r,colMask s) ∈ positiveSites q 6 7
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨(row_data r).1,(col_data s).1⟩,
    labels_fit r s,?_⟩
  rcases r with ⟨k,i⟩
  rcases s with ⟨z,j,b⟩
  have g := synthesis q k z (step_ne i) (four_ray_ne j)
  cases b
  · apply positive_of_channels (A := evenWord q k (step i) z (fourRay j))
      (B := oddWord q k (step i) z (fourRay j))
    simpa only [rowMask,colMask,pack_even,pack_odd] using g
  · apply positive_of_channels (A := evenWord q k (step i) z (fourRay j))
      (B := -(oddWord q k (step i) z (fourRay j)))
    simpa only [rowMask,colMask,pack_even,pack_odd] using g.exchange

/-- Both inequalities use the original ordered q matrix. -/
theorem labelled_rank (q : C22ProjectiveRoot) (r : RowLabel) (s : ColLabel) :
    (c22OrderedFourierMinor q (rowMask r) (colMask s)).rank = 5 := by
  have hp : (rowMask r,colMask s) ∈ positiveSites q 6 7 := labelled_positive q (r,s)
  exact (alternatives hp).2.2.1

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
