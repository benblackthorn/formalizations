module

public import Cyc22BandEightOneRepeatPhysicalChartLabels

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open scoped BigOperators
open AdjFold.Twelve (opp)
open ZeroRepeat (omittedCols)

/-- Exact normalized table. Coordinates are canonical F11 residues, not
the integer representatives of any alternative root or affine chart. -/
@[expose] def normalizedOneRepeatAccepted : Finset OneRepeatNormalizedChart :=
  {
    ⟨{0,1,2,9,10},0,{2,3,8,9}⟩,
    ⟨{0,1,2,9,10},0,{2,4,7,9}⟩,
    ⟨{0,1,2,9,10},0,{2,5,6,9}⟩,
    ⟨{0,1,2,9,10},0,{3,4,7,8}⟩,
    ⟨{0,1,2,9,10},0,{3,5,6,8}⟩,
    ⟨{0,1,2,9,10},0,{4,5,6,7}⟩,
    ⟨{0,1,3,8,10},0,{2,3,8,9}⟩,
    ⟨{0,1,3,8,10},0,{2,4,7,9}⟩,
    ⟨{0,1,3,8,10},0,{2,5,6,9}⟩,
    ⟨{0,1,3,8,10},0,{3,4,7,8}⟩,
    ⟨{0,1,3,8,10},0,{3,5,6,8}⟩,
    ⟨{0,1,3,8,10},0,{4,5,6,7}⟩,
    ⟨{0,1,4,7,10},0,{2,3,8,9}⟩,
    ⟨{0,1,4,7,10},0,{2,4,7,9}⟩,
    ⟨{0,1,4,7,10},0,{2,5,6,9}⟩,
    ⟨{0,1,4,7,10},0,{3,4,7,8}⟩,
    ⟨{0,1,4,7,10},0,{3,5,6,8}⟩,
    ⟨{0,1,4,7,10},0,{4,5,6,7}⟩,
    ⟨{0,1,4,7,10},4,{2,3,5,6}⟩,
    ⟨{0,1,4,7,10},7,{5,6,8,9}⟩,
    ⟨{0,1,5,6,10},0,{2,3,8,9}⟩,
    ⟨{0,1,5,6,10},0,{2,4,7,9}⟩,
    ⟨{0,1,5,6,10},0,{2,5,6,9}⟩,
    ⟨{0,1,5,6,10},0,{3,4,7,8}⟩,
    ⟨{0,1,5,6,10},0,{3,5,6,8}⟩,
    ⟨{0,1,5,6,10},0,{4,5,6,7}⟩
  }

/-- Two explicit normalized B3 charts with common omissions. -/
@[expose] def normalizedOneRepeatB3 : Finset OneRepeatNormalizedChart :=
  {⟨{0,1,4,7,10},4,{2,3,5,6}⟩,⟨{0,1,4,7,10},7,{5,6,8,9}⟩}

/-- Both original shores are centrally symmetric after the independent
physical affine normalizations. The repeated column must be the center. -/
@[expose] def OneRepeatNormalizedChart.commonReflection (A : OneRepeatNormalizedChart) : Prop :=
  A.h = 0 ∧ A.Z.image (fun z : K => -z) = A.Z ∧ A.H.image (fun z : K => -z) = A.H

instance (A : OneRepeatNormalizedChart) : Decidable A.commonReflection := by
  exact inferInstanceAs (Decidable (A.h = 0 ∧ A.Z.image (fun z : K => -z) = A.Z ∧
    A.H.image (fun z : K => -z) = A.H))

/-- Only the 26 literal accepted names are used here, not a test over
the determinant space. In particular this does not prove sufficiency. -/
theorem normalized_accepted_shape (A : OneRepeatNormalizedChart)
    (accepted : A ∈ normalizedOneRepeatAccepted) :
    A.commonReflection ∨ A ∈ normalizedOneRepeatB3 := by
  have read :
      normalizedOneRepeatAccepted.filter (fun B => B.commonReflection ∨
        B ∈ normalizedOneRepeatB3) = normalizedOneRepeatAccepted := by decide +kernel
  have h : A ∈ normalizedOneRepeatAccepted.filter
      (fun B => B.commonReflection ∨ B ∈ normalizedOneRepeatB3) := read.symm ▸ accepted
  exact (Finset.mem_filter.mp h).2

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
